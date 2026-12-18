import Milton.P9.Chamber
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
Protected face columns and short access segments. The first of two
tangential directions carries the group offsets. The second carries
the port legs and retains the common half-integer row centers.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set
variable {d M : ℕ} {ι : Type} {t s : Fin d → Fin d} {u : ι → ℝ} {w ρ : ℝ}

structure Layout (t s : Fin d → Fin d) (u : ι → ℝ) (w ρ : ℝ) (M : ℕ) : Prop where
  dim : 3 ≤ d
  size : 4 ≤ M
  tangent : ∀ i, t i ≠ i
  side : ∀ i, s i ≠ i
  axes : ∀ i, s i ≠ t i
  offset : ∀ j, |u j| ≤ 1/8
  thick : 0 < w
  narrow : w < 1/64
  radius : 0 < ρ
  small : ρ < 1/32
  spacing : ∀ j k, j ≠ k → 4*ρ < |u j - u k|

def index (j : Lane d M ι) (a : Fin d) (ha : a ≠ j.1) : ℕ :=
  (j.2.1 ⟨a,ha⟩).val

theorem index_lt (j : Lane d M ι) (a : Fin d) (ha : a ≠ j.1) :
    index j a ha < M := (j.2.1 ⟨a,ha⟩).isLt

theorem same_index {m n : ℕ} {x : ℝ}
    (hm : |x-((m:ℝ)+1/2)| ≤ 1/4) (hn : |x-((n:ℝ)+1/2)| ≤ 1/4) : m = n := by
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn
  rcases lt_trichotomy m n with h|h|h
  · have he : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from h)
    linarith
  · exact h
  · have he : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from h)
    linarith

theorem tile_bounds {n : ℕ} (hn : n < M) {x : ℝ}
    (hx : |x - ((n:ℝ)+1/2)| ≤ 1/4) : 1/4 ≤ x ∧ x ≤ (M:ℝ)-1/4 := by
  have he : (n:ℝ)+1 ≤ M := by exact_mod_cast (show n+1 ≤ M from hn)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem anchor_tangent (j : Lane d M ι) (a : Fin d) (ha : a ≠ j.1) :
    anchor t u j a =
      ((index j a ha:ℝ)+1/2) + (if a = t j.1 then u j.2.2 else 0) := by
  have hc : tileCenter j.1 j.2.1 M a = (index j a ha:ℝ)+1/2 := by
    simp [tileCenter,ha,index]
  rw [anchor,Pi.add_apply,hc,Pi.smul_apply,smul_eq_mul]
  by_cases ht : a = t j.1
  · subst a
    rw [ite_eq_left rfl,Pi.single_eq_same,mul_one]
  · rw [ite_eq_right ht,Pi.single_eq_of_ne ht,mul_zero]

namespace Layout
variable (A : Layout t s u w ρ M)
include A

theorem axial (j : Lane d M ι) : anchor t u j j.1 = M := by
  rw [anchor,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (A.tangent j.1).symm,
    smul_zero,add_zero]
  simp [tileCenter]

theorem anchor_row (j : Lane d M ι) :
    anchor t u j (s j.1) = (index j (s j.1) (A.side j.1):ℝ) + 1/2 := by
  rw [anchor_tangent _ _ (A.side j.1),ite_eq_right (A.axes _),add_zero]

theorem fit_coord (j : Lane d M ι) {x : X d}
    (hx : x ∈ casing j.1 (anchor t u j) w (2*ρ)) (a : Fin d) (ha : a ≠ j.1) :
    |x a - ((index j a ha:ℝ)+1/2)| ≤ 1/4 := by
  have hg := hx.2 a ha
  rw [anchor_tangent _ _ ha] at hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  obtain ⟨h₃,h₄⟩ := abs_le.mp (A.offset j.2.2)
  by_cases he : a = t j.1
  · rw [ite_eq_left he] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith [A.small]
  · rw [ite_eq_right he] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith [A.small]

theorem fit (j : Lane d M ι) (x : X d)
    (hx : x ∈ casing j.1 (anchor t u j) w (2*ρ)) (a : Fin d) (ha : a ≠ j.1) :
    |x a - tileCenter j.1 j.2.1 0 a| ≤ 1/4 := by
  simpa only [tileCenter,dite_eq_right ha,index] using A.fit_coord j hx a ha

theorem tangent_bounds (j : Lane d M ι) {x : X d}
    (hx : x ∈ casing j.1 (anchor t u j) w (2*ρ)) (a : Fin d) (ha : a ≠ j.1) :
    1/4 ≤ x a ∧ x a ≤ (M:ℝ)-1/4 :=
  tile_bounds (index_lt j a ha) (A.fit_coord j hx a ha)

theorem axial_bounds (j : Lane d M ι) {x : X d}
    (hx : x ∈ casing j.1 (anchor t u j) w (2*ρ)) :
    (M:ℝ) - 1/4 < x j.1 := by
  have h := hx.1
  rw [A.axial j] at h
  linarith [(abs_le.mp h).1,A.narrow]

theorem separate : Pairwise fun j k : Lane d M ι =>
    Disjoint (casing j.1 (anchor t u j) w (2*ρ)) (casing k.1 (anchor t u k) w (2*ρ)) := by
  intro j k hjk
  apply disjoint_left.mpr
  intro x hx hy
  have hi : j.1 = k.1 := by
    by_contra hne
    exact (A.axial_bounds j hx).not_ge (A.tangent_bounds k hy _ hne).2
  rcases j with ⟨i,a,l⟩
  rcases k with ⟨i',a',l'⟩
  change i = i' at hi
  subst i'
  have he : a = a' := by
    funext r
    apply Fin.ext
    exact same_index (A.fit_coord _ hx r.val r.property) (A.fit_coord _ hy r.val r.property)
  subst a'
  have h₁ := hx.2 (t i) (A.tangent i)
  have h₂ := hy.2 (t i) (A.tangent i)
  change |x (t i) - anchor t u ⟨i,a,l⟩ (t i)| ≤ 2*ρ at h₁
  change |x (t i) - anchor t u ⟨i,a,l'⟩ (t i)| ≤ 2*ρ at h₂
  simp only [anchor,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at h₁ h₂
  have hne : l ≠ l' := by rintro rfl; exact hjk rfl
  apply (A.spacing l l' hne).not_ge
  rw [abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  constructor <;> linarith

theorem leg (j : Lane d M ι) (x : X d) (hx : x ∈ segment ℝ (anchor t u j) (port t s u ρ j)) :
    x ∈ casing j.1 (anchor t u j) w (2*ρ) ∧ x j.1 = M := by
  rw [segment_eq_image] at hx
  obtain ⟨θ,hθ,rfl⟩ := hx
  have he : (1-θ) • anchor t u j + θ • port t s u ρ j =
      anchor t u j + (θ*(2*ρ)) • Pi.single (s j.1) 1 := by
    unfold port
    module
  simp only [he]
  have hi : (anchor t u j + (θ*(2*ρ)) • Pi.single (s j.1) 1 : X d) j.1 = M := by
    rw [Pi.add_apply,A.axial,Pi.smul_apply,Pi.single_eq_of_ne (A.side j.1).symm,
      smul_zero,add_zero]
  refine ⟨⟨?_,?_⟩,hi⟩
  · rw [hi,A.axial,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) A.thick.le
  intro a _
  rw [Pi.add_apply,Pi.smul_apply,add_sub_cancel_left,smul_eq_mul]
  by_cases h : a = s j.1
  · rw [h,Pi.single_eq_same,mul_one,abs_of_nonneg (mul_nonneg hθ.1
      (mul_nonneg (by norm_num) A.radius.le))]
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) A.radius.le) hθ.2
  · rw [Pi.single_eq_of_ne h, mul_zero,abs_zero]
    exact mul_nonneg (by norm_num) A.radius.le

end Layout
end Milton.P9.Collar
