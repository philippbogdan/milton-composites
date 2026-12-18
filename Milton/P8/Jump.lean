import Milton.Defs.P8
import Milton.Common.Isotropic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The same normalization works in both phases. Orthogonality against
all symmetric rank-one jumps is exactly the zero-traction condition.
The intersection of the jump spaces over unit normals vanishes.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ}

theorem strainJump_smul (n : X d) {r : ℝ} (hr : r ≠ 0) :
    strainJump (r • n) = strainJump n := by
  ext F
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨r • a, fun i j => ?_⟩
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨a, ha⟩
    refine ⟨r⁻¹ • a, fun i j => ?_⟩
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

theorem jump_smul (p : Phase) (n : X d) {r : ℝ} (hr : r ≠ 0) :
    jump p (r • n) = jump p n := by
  cases p <;> simp only [jump, strainJump_smul n hr]

theorem normalize_jump (p : Phase) {n : X d} (hn : n ≠ 0) :
    ∃ m, unitNormal m ∧ jump p n = jump p m := by
  let s := ∑ i, (n i)^2
  have hs : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (show n i ≠ 0 from hi))
      (Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i))
  have hr := (Real.sqrt_pos.mpr hs).ne'
  refine ⟨(Real.sqrt s)⁻¹ • n, ?_, (jump_smul p n (inv_ne_zero hr)).symm⟩
  simp only [unitNormal, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt hs.le, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hs.ne'

theorem inner_strainJump {a n : X d} {F : V d}
    (hF : ∀ i j, F.val (i,j) = (a i * n j + n i * a j) / 2) (H : V d) :
    ⟪F,H⟫_ℝ = ∑ i, a i * (∑ j, H.val (i,j) * n j) := by
  rw [inner_eq_sum]
  have hswap :
      (∑ i, ∑ j, a j * (H.val (i,j) * n i)) =
        ∑ i, a i * (∑ j, H.val (i,j) * n j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H.property j i]
  calc
    _ = ∑ i, ∑ j, (a i * (H.val (i,j) * n j) + a j * (H.val (i,j) * n i)) / 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hF]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
      ring

theorem mem_orthogonal_strainJump (n : X d) (H : V d) :
    H ∈ (strainJump n)ᗮ ↔ ∀ i, ∑ j, H.val (i,j) * n j = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h i
    let a : X d := Pi.single i 1
    let F := sym (fun l j => a l * n j)
    have hF : ∀ l j, F.val (l,j) = (a l * n j + n l * a j) / 2 := by
      intro l j
      change (a l * n j + a j * n l) / 2 = _
      rw [mul_comm (a j)]
    have hv := h F ⟨a, hF⟩
    rw [inner_strainJump hF] at hv
    simpa [a, Pi.single_apply, ite_mul] using hv
  · rintro h H' ⟨a, ha⟩
    rw [inner_strainJump ha]
    simp [h]

theorem jump_orthogonal (p : Phase) (n : X d) :
    (jump p n)ᗮ = jump p.other n := by
  cases p <;> simp only [jump, Phase.other, Submodule.orthogonal_orthogonal]

private theorem diagonal_zero (hd : 2 ≤ d) {F : V d}
    (h : ∀ n, n ≠ 0 → F ∈ strainJump n) (i : Fin d) : F.val (i,i) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, by intro hj; have := congrArg Fin.val hj; simp [hi] at this⟩
    · exact ⟨⟨0, by omega⟩, by intro hj; have := congrArg Fin.val hj; simp [hi] at this⟩
  obtain ⟨a, ha⟩ := h (Pi.single j 1)
    (by intro hj'; have := congrFun hj' j; simp at this)
  rw [ha]
  simp [hj]

/-- No nonzero mode belongs to all the allowed jump spaces. -/
theorem exists_not_mem_jump (hd : dimOK d) (p : Phase) {e : V d} (he : e ≠ 0) :
    ∃ n, unitNormal n ∧ e ∉ jump p n := by
  by_contra! h
  have hall (n : X d) (hn : n ≠ 0) : e ∈ jump p n := by
    obtain ⟨m, hm, hm'⟩ := normalize_jump p hn
    rw [hm']
    exact h m hm
  apply he
  apply Subtype.ext
  ext ⟨i,j⟩
  change e.val (i,j) = 0
  cases p with
  | void =>
    have hl : 2 ≤ d := by unfold dimOK at hd; omega
    have hdiag := diagonal_zero hl (F := e) hall
    by_cases hij : i = j
    · subst j
      exact hdiag i
    let n : X d := Pi.single i 1 + Pi.single j 1
    have hi : n i = 1 := by simp [n, hij]
    have hj : n j = 1 := by simp [n, Ne.symm hij]
    have hn : n ≠ 0 := by intro h0; simp [h0] at hi
    obtain ⟨a, ha⟩ := hall n hn
    have h1 := ha i i
    have h2 := ha j j
    rw [hdiag, hi] at h1
    rw [hdiag, hj] at h2
    rw [ha, hi, hj]
    linarith
  | rigid =>
    have hm := hall (Pi.single j 1)
      (by intro hn; have := congrFun hn j; simp at this)
    have hx := (mem_orthogonal_strainJump _ e).mp hm i
    simpa [Pi.single_apply] using hx

end Milton.P8
