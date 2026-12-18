import Milton.P8.RigidMotions
import Mathlib.Analysis.Calculus.Rademacher

/-!
The unit-step contract for rigid link mechanisms. All sets below are
expressed in lattice coordinates. The motion of a body acts on the
corresponding physical vectors. The trace criterion uses a whole line
segment in dimension three, and only the common point in the plane.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Pointwise

variable {d : ℕ} {L : Lattice d} {s t F : Set (X d)} {u v : X d → X d}
variable {m n : Motion d} {x y q b : X d} {H : V d}

structure Body (s : Set (X d)) : Prop where
  compact : IsCompact s
  convex : Convex ℝ s
  thick : (interior s).Nonempty

def Matches (L : Lattice d) (u : X d → X d) (s : Set (X d)) (m : Motion d) : Prop :=
  ∀ᵐ x ∂volume, x ∈ interior s → u x = m (L x)

/-- A motion based at x, with its translation equal to the velocity there. -/
def Near (L : Lattice d) (u : X d → X d) (x : X d) (m : Motion d) : Prop :=
  ∃ U : Set (X d), IsOpen U ∧ x ∈ U ∧
    ∀ᵐ y ∂volume, y ∈ U → u y = m (L (y-x))

structure Coherent (L : Lattice d) (F : Set (X d)) (u : X d → X d) : Prop where
  rigid : ∀ s, Body s → s ⊆ F → ∃ m, Matches L u s m
  contact : ∀ s t, Body s → Body t → s ⊆ F → t ⊆ F →
    ∀ m n, Matches L u s m → Matches L u t n →
    ∀ x ∈ s ∩ t, (d = 2 ∨ ∃ y ∈ s ∩ t, y ≠ x) → m (L x) = n (L x)

/-- Local rigidity with an actual representative on a neighborhood. -/
def ExactRigid (L : Lattice d) (F : Set (X d)) (u : X d → X d) : Prop :=
  ∀ᵐ x ∂volume, x ∈ F →
    ∃ m : Motion d, ∀ᶠ y in 𝓝 x, y ∈ F ∧ u y = m (L y)

def Reads (L : Lattice d) (q b : X d) (m n : Motion d) : Prop :=
  dotProduct (L b) (n.base - m.base) = dotProduct (L b) (m.rot (L q)) ∧
  dotProduct (L b) (n.rot (L q)) = dotProduct (L b) (m.rot (L q))

def Deduced (L : Lattice d) (q b : X d) (F : Set (X d)) : Prop :=
  ∀ u, Coherent L F u → ∃ m n, Near L u 0 m ∧ Near L u q n ∧ Reads L q b m n

def IsLip {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E'] (f : E → E') : Prop :=
  ∃ K, LipschitzWith K f

def Realized (L : Lattice d) (q b : X d) (F : Set (X d)) : Prop :=
  ∀ (H : V d) (A : X d →L[ℝ] X d), Spin A →
    dotProduct (L b) (stretch H (L q) - A (L q)) = 0 →
    ∃ f : X d → X d, IsLip f ∧
      (∀ x, ‖x‖ ≤ 1/4 → f x = A (L x) - stretch H (L x)) ∧
      (∀ x, ‖x-q‖ ≤ 1/4 → f x = A (L (x-q)) - stretch H (L (x-q))) ∧
      ExactRigid L F (fun x => stretch H (L x) + f x)

structure Template (L : Lattice d) (q b : X d) (F : Set (X d)) : Prop where
  compact : IsCompact F
  regular : volume (frontier F) = 0
  thin : ∀ x ∈ F, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ‖x - a • q‖ ≤ 1/100
  force : Deduced L q b F
  recover : Realized L q b F

def Templates (d : ℕ) [NeZero d] : Prop :=
  ∀ (L : Lattice d) (i : Dir d) (b : X d), b (axis i) ≠ 0 →
    ∃ F, Template L (step i) b F

end Milton.P8.Rigid
