import Milton.Defs.P6
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
The physical realization of a response is an ordinary periodic-cell limit.
Use one normalized torus and one indicator sequence for every ratio and load.
The closure of the Fourier gradients is the space of mean-zero L² gradients
of periodic scalar potentials. Orthogonality tests weak divergence.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter
open scoped Topology InnerProductSpace Classical

-- Use the same normalized Haar measure as the multi-dimensional Fourier library.
attribute [scoped instance] instMeasureSpaceUnitAddCircle

scoped instance unitMass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
  infer_instance

abbrev T := UnitAddTorus (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure T)
abbrev W := PiLp 2 (fun _ : Fin 3 => H)

def load (e : Fin 3 → ℂ) : W :=
  WithLp.toLp 2 fun i => Lp.const 2 (volume : Measure T) (e i)

def mode (k : Fin 3 → ℤ) : H := UnitAddTorus.mFourierLp 2 k

def G : Submodule ℂ W :=
  (Submodule.span ℂ (Set.range (fun k : Fin 3 → ℤ =>
    (WithLp.toLp 2 fun i => (k i : ℂ) • mode k : W)))).topologicalClosure

def mean (J : W) (i : Fin 3) : ℂ := ∫ x : T, (J i) x

def Solves (s : Set T) (z : ℂ) (e : Fin 3 → ℂ) (E J : W) : Prop :=
  E - load e ∈ G ∧ J ∈ Gᗮ ∧
    ∀ i, ∀ᵐ x : T, (J i) x = (if x ∈ s then z else 1) * (E i) x

/-- One geometry per stage, at exact fraction and before all measurements.
The limiting tensor acts on all applied vectors, including off-axis loads. -/
def Realizes (t : Tree) : Prop :=
  ∃ s : ℕ → Set T, (∀ n, MeasurableSet (s n) ∧ volume.real (s n) = frac t) ∧
    ∀ z : ℂ, slit z → ∀ e : Fin 3 → ℂ, ∃ E J : ℕ → W,
      (∀ n, Solves (s n) z e (E n) (J n)) ∧
      ∀ i, Tendsto (fun n => mean (J n) i) atTop (𝓝 (eval t z i * e i))

end Milton.P6
