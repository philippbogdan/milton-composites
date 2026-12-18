import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
Whole-cell small-strain elasticity. The period basis acts on physical points
of ℝᵈ. All averages have mass one. Weak equations and L² spaces use this
measure on the whole period, including the extreme phase.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff

abbrev X (d : ℕ) := Fin d → ℝ
abbrev Lattice (d : ℕ) := X d ≃L[ℝ] X d
abbrev Array₂ (d : ℕ) := Fin d → Fin d → ℝ

/-- Symmetric matrices with the Frobenius inner product, counting both
off-diagonal entries. -/
def symSubspace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) where
  carrier := {Q | ∀ i j, Q (i,j) = Q (j,i)}
  add_mem' := by
    intro x y hx hy i j
    change x (i,j) + y (i,j) = x (j,i) + y (j,i)
    rw [hx i j, hy i j]
  zero_mem' := by intro i j; rfl
  smul_mem' := by
    intro r x hx i j
    change r * x (i,j) = r * x (j,i)
    rw [hx i j]

abbrev V (d : ℕ) := ↥(symSubspace d)
abbrev Tensor (d : ℕ) := V d →L[ℝ] V d
abbrev Field (d : ℕ) := X d → V d

variable {d : ℕ}

def sym (G : Array₂ d) : V d :=
  ⟨WithLp.toLp 2 (fun ij => (G ij.1 ij.2 + G ij.2 ij.1) / 2), by
    intro i j
    exact congrArg (· / (2 : ℝ)) (add_comm (G i j) (G j i))⟩

def trace (F : V d) : ℝ := ∑ i, F.val (i,i)
def quad (D : Tensor d) (F : V d) : ℝ := ⟪F, D F⟫_ℝ
def selfAdj (D : Tensor d) : Prop := ∀ F H, ⟪F, D H⟫_ℝ = ⟪D F, H⟫_ℝ
def psd (D : Tensor d) : Prop := selfAdj D ∧ ∀ F, 0 ≤ quad D F
def pd (D : Tensor d) : Prop := selfAdj D ∧ ∀ F, F ≠ 0 → 0 < quad D F
def isotropic (D : Tensor d) (κ μ : ℝ) : Prop :=
  selfAdj D ∧ ∀ F, quad D F = 2 * μ * ⟪F, F⟫_ℝ + (κ - 2 * μ / d) * trace F ^ 2

/-- Periodic representative on the universal cover. -/
def periodic (L : Lattice d) {α : Type*} (z : X d → α) : Prop :=
  ∀ (n : Fin d → ℤ) (x : X d), z (x + L (fun i => ↑(n i))) = z x

/-- Normalized Lebesgue measure on a period parallelepiped, expressed as
the pushforward from a unit cube. -/
def periodMeasure (L : Lattice d) : Measure (X d) :=
  Measure.map L (volume.restrict (Icc (0 : X d) (fun _ => (1 : ℝ))))

structure Cell (d : ℕ) where
  lattice : Lattice d
  solid : Set (X d)
  measurable : NullMeasurableSet solid (periodMeasure lattice)
  repeats : periodic lattice (fun x => x ∈ solid)

def Cell.avg (c : Cell d) := periodMeasure c.lattice
def Cell.frac (c : Cell d) : ℝ := c.avg.real c.solid

/-- A periodic H¹ displacement and its full weak gradient. Test in physical
coordinates against all smooth periodic scalar functions, including constants. -/
def weakGradient (c : Cell d) (w : X d → X d) (G : X d → Array₂ d) : Prop :=
  periodic c.lattice w ∧ periodic c.lattice G ∧
  MemLp w 2 c.avg ∧ MemLp G 2 c.avg ∧
  ∀ (φ : X d → ℝ), ContDiff ℝ ∞ φ → periodic c.lattice φ →
    ∀ i j, (∫ x, G x i j * φ x ∂c.avg) =
      -(∫ x, w x i * fderiv ℝ φ x (Pi.single j 1) ∂c.avg)

def atMean (c : Cell d) (F : V d) (z : Field d) : Prop :=
  periodic c.lattice z ∧ MemLp z 2 c.avg ∧ (∫ x, z x ∂c.avg) = F

def strain (c : Cell d) (F : V d) (z : Field d) : Prop :=
  atMean c F z ∧ ∃ w G, weakGradient c w G ∧
    ∀ᵐ x ∂c.avg, z x = F + sym (G x)

/-- Weak equilibrium. Testing against periodic H¹ displacements is
row-wise distributional divergence zero for a symmetric L² stress. -/
def stress (c : Cell d) (H : V d) (y : Field d) : Prop :=
  atMean c H y ∧ ∀ w G, weakGradient c w G →
    (∫ x, ⟪sym (G x), y x⟫_ℝ ∂c.avg) = 0

inductive Phase where
  | void
  | rigid
  deriving DecidableEq

def Phase.other : Phase → Phase
  | .void => .rigid
  | .rigid => .void

def primal (c : Cell d) (p : Phase) (F : V d) (z : Field d) : Prop :=
  match p with
  | .void => strain c F z
  | .rigid => stress c F z

def dual (c : Cell d) (p : Phase) (H : V d) (y : Field d) : Prop :=
  primal c p.other H y ∧ ∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0

def energy (c : Cell d) (D : Tensor d) (z : Field d) : ℝ :=
  ∫ x in c.solid, quad D (z x) ∂c.avg

/-- D is the stiffness for void and the compliance for rigidity. The
same cell and tensor serve every loading. IsGLB requires a genuine
finite infimum, with no requirement that a primal minimizer exist. -/
def response (c : Cell d) (p : Phase) (D T : Tensor d) : Prop :=
  selfAdj T ∧ ∀ F, IsGLB {r | ∃ z, primal c p F z ∧ r = energy c D z} (quad T F)

end Milton.Elastic
