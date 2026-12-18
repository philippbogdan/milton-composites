import Milton.P9.Block
import Milton.P9.Sweep

/-!
# Resultant and couple of a group of face loads

The virtual point fixes a first moment even when the physical supports
are far away. Only the skew part of that first moment enters torque.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff
variable {d M : ℕ}

def facePoint (M : ℕ) (i : Fin d) : X d :=
  fun j => (M:ℝ)/2 + if j = i then (M:ℝ)/2 else 0

def step (M : ℕ) (i : Fin d) : X d := (M:ℝ) • Pi.single i 1

structure Packet (K : Set (X d)) (C : ℝ) (o v : X d) (g : X d → X d) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  inside : tsupport g ⊆ K
  bound : ∀ x, ‖g x‖ ≤ C
  force : (∫ x, g x) = v
  couple : ∀ j k, (∫ x, x j * g x k) - (∫ x, x k * g x j) = o j * v k - o k * v j

def perFace (i : Fin d) (P : FaceTile M i → X d → ℝ) (v : X d) (x : X d) : X d :=
  ∑ k, P k x • v

end Milton.P9
