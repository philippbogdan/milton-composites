import Milton.P9.Corridor
import Milton.P9.CorridorThickening
import Milton.Common.Route
import Mathlib.Tactic.LinearCombination

/-!
Attach the whole middle collar of every primary column to its access
port. The entire attachment stays inside the double-width casing,
and every attachment is contained in the open collar gap.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set

variable {d M : ℕ} {κ γ : Type} {U : Set (X d)}
variable {t s : Fin d → Fin d} {u : γ → ℝ} {w ρ B : ℝ}
variable {A : Lane d M γ → κ}

def caseBox (t : Fin d → Fin d) (u : γ → ℝ) (w ρ : ℝ) (j : Lane d M γ) :=
  casing j.1 (anchor t u j) w ρ

def middle (t : Fin d → Fin d) (u : γ → ℝ) (w B : ℝ) (j : Lane d M γ) :=
  slab j.1 (anchor t u j) w B (-1/8) (1/8)

def legPiece (t s : Fin d → Fin d) (u : γ → ℝ) (ρ : ℝ) (j : Lane d M γ) :=
  segment ℝ (anchor t u j) (port t s u ρ j)

def attached (t s : Fin d → Fin d) (u : γ → ℝ) (w ρ B : ℝ) (j : Lane d M γ) :=
  legPiece t s u ρ j ∪ middle t u w B j

abbrev Named (A : Lane d M γ → κ) (k : κ) := {j // A j = k}

def starts (t s : Fin d → Fin d) (u : γ → ℝ) (ρ : ℝ) (A : Lane d M γ → κ) (k : κ) :=
  range fun j : Named A k => port t s u ρ j.val

def guards (t s : Fin d → Fin d) (u : γ → ℝ) (ρ : ℝ) (A : Lane d M γ → κ) (k : κ) :=
  ⋃ j : Named A k, legPiece t s u ρ j.val

theorem slab_closed (i : Fin d) (o : X d) (v B a b : ℝ) :
    IsClosed (slab i o v B a b) := by
  simp only [slab,ofPred_and,ofPred_forall]
  refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem slab_convex (i : Fin d) (o : X d) (v B a b : ℝ) :
    Convex ℝ (slab i o v B a b) := by
  intro x hx y hy r s hr hs hrs
  have he (k) : (r • x + s • y) k - o k = r • (x k - o k) + s • (y k - o k) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination o k * hrs
  constructor
  · rw [he]
    exact (convex_Icc _ _ : Convex ℝ (Icc (a*v) (b*v))) hx.1 hy.1 hr hs hrs
  · intro k hk
    rw [he,abs_le]
    exact (convex_Icc (-((6*B+1)*v)) ((6*B+1)*v))
      (abs_le.mp (hx.2 k hk)) (abs_le.mp (hy.2 k hk)) hr hs hrs

theorem closed_case (i : Fin d) (o : X d) (w ρ : ℝ) : IsClosed (casing i o w ρ) := by
  simp only [casing,ofPred_and,ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

def gapBox (d M : ℕ) (w : ℝ) :=
  Icc (fun _ : Fin d => 8*w) (fun _ => (M:ℝ)+8*w)

theorem gap_subset : gap d M w ⊆ gapBox d M w :=
  fun _ hx => ⟨fun j => (hx.1 j).1.le,fun j => (hx.1 j).2.le⟩

theorem gap_open : IsOpen (gap d M w) := by
  rw [gap,ofPred_and,ofPred_exists,ofPred_forall]
  exact (isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (continuous_apply _)).inter
    (isOpen_iUnion fun i => isOpen_lt (by fun_prop) continuous_const)

theorem start_leg (k : κ) : starts t s u ρ A k ⊆ guards t s u ρ A k := by
  rintro _ ⟨j,rfl⟩
  exact mem_iUnion.mpr ⟨j,right_mem_segment _ _ _⟩

theorem guards_family [Fintype γ] (k : κ) : SegmentFamily (guards t s u ρ A k) := by
  classical
  exact SegmentFamily.of_iUnion (fun j : Named A k => anchor t u j.val)
    (fun j => port t s u ρ j.val)

theorem all_guards_family [Fintype γ] :
    SegmentFamily (⋃ k, guards t s u ρ A k) := by
  have he : (⋃ k, guards t s u ρ A k) =
      ⋃ j : Lane d M γ, legPiece t s u ρ j := by
    ext x
    simp only [guards,mem_iUnion]
    exact ⟨fun ⟨_,j,h⟩ => ⟨j.val,h⟩,fun ⟨j,h⟩ => ⟨A j,⟨j,rfl⟩,h⟩⟩
  rw [he]
  exact SegmentFamily.of_iUnion (anchor t u) (port t s u ρ)

end Milton.P9.Collar
