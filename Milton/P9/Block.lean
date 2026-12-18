import Milton.P9.Trials

/-! Face tiles and translated end loads on a cubic block of side M. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

abbrev FaceTile (M : ℕ) (i : Fin d) := {j : Fin d // j ≠ i} → Fin M

def tileCenter {M : ℕ} (i : Fin d) (k : FaceTile M i) (s : ℝ) : X d :=
  fun j => if h : j = i then s else ((k ⟨j,h⟩).val : ℝ) + 1/2

def tileSlot {M : ℕ} (i : Fin d) (k : FaceTile M i) (u v : ℝ) : Set (X d) :=
  {x | x i ∈ Icc u v ∧ ∀ j ≠ i, |x j - tileCenter i k 0 j| ≤ 1/4}

def core (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | ∀ j, x j ∈ Ioo (8*w) ((M:ℝ) - 8*w)}

def bulk (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | ∀ j, x j ∈ Icc (3*w/4) ((M:ℝ) - 3*w/4)}

def column (S : V d) (i : Fin d) : X d := fun j => S.val (j,i)

structure TileLoad {M : ℕ} (i : Fin d) (k : FaceTile M i)
    (u v s C : ℝ) (P : X d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  inside : tsupport P ⊆ tileSlot i k u v
  bound : ∀ x, |P x| ≤ C
  mass : (∫ x, P x) = 1
  first : ∀ j, (∫ x, x j * P x) = tileCenter i k s j

abbrev FacePressure (d M : ℕ) := ∀ i : Fin d, FaceTile M i → X d → ℝ

def faceLoad {M : ℕ} (S : V d) (P : FacePressure d M) (i : Fin d) (x : X d) : X d :=
  ∑ k : FaceTile M i, P i k x • column S i

end Milton.P9
