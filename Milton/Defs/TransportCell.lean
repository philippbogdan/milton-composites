import Milton.Defs.Transport
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space

/-! Real periodic fields. The gradients of smooth trigonometric polynomials
are dense in the gradients of periodic H¹ potentials. We use the closed
span directly. Every field in this subspace has zero mean. -/
noncomputable section
namespace Milton.Transport
open MeasureTheory
open scoped Classical

attribute [scoped instance] instMeasureSpaceUnitAddCircle

scoped instance unitMass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
  infer_instance

abbrev T (d : ℕ) := UnitAddTorus (Fin d)
abbrev H (d : ℕ) := Lp ℝ 2 (volume : Measure (T d))
abbrev Field (d m : ℕ) := Fin m → Fin d → H d

variable {d m : ℕ}

def mode (k : Fin d → ℤ) (b : Bool) : H d :=
  let φ := UnitAddTorus.mFourier k
  let ψ : C(T d, ℝ) :=
    if b then ⟨fun x => (φ x).im, Complex.continuous_im.comp φ.continuous⟩
    else ⟨fun x => (φ x).re, Complex.continuous_re.comp φ.continuous⟩
  ContinuousMap.toLp 2 volume ℝ ψ

def G (d : ℕ) : Submodule ℝ (Fin d → H d) :=
  (Submodule.span ℝ {v | ∃ (k : Fin d → ℤ) (b : Bool),
    v = fun i => (k i : ℝ) • mode k b}).topologicalClosure

def Compatible (g : Field d m) : Prop := ∀ j, g j ∈ G d

def meanEnergy (W : X d m → ℝ) (F : X d m) (g : Field d m) : ℝ :=
  ∫ x : T d, W (fun j i => F j i + (g j i) x)

def energy (s : Set (T d)) (L : Bool → X d m → ℝ) (F : X d m) (g : Field d m) : ℝ :=
  ∫ x : T d, L (if x ∈ s then true else false) (fun j i => F j i + (g j i) x)

def cellPower (s : Set (T d)) (L : Bool → X d m → ℝ) (F : X d m) : ℝ :=
  sInf {r | ∃ g, Compatible g ∧ r = energy s L F g}

/-- The two rectangles where exactly one of the cut tests holds.
Use the [0,1) representative of each circle coordinate. -/
def square : Set (T 2) :=
  {x | ((AddCircle.equivIco (1 : ℝ) 0 (x 0)).val < 2/5) ≠
        ((AddCircle.equivIco (1 : ℝ) 0 (x 1)).val < 1/5)}

end Milton.Transport
