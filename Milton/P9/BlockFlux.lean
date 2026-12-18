import Milton.P9.BlockDivergence

/-!
Combine the profile, the independent replacements at each face
and the small high-face term. The signs give the exact physical
divergence for cancellation with translated network ends.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic

variable {d M : ℕ} {w C A η : ℝ} {φ : ℝ → ℝ} {q : Fin M → ℝ → ℝ}
variable {S D : V d} {P Q : FacePressure d M}

theorem total_sub (S D : V d) (η : ℝ) (P : FacePressure d M) :
    total (S - η • D) P = total S P - η • total D P := by
  have he (i : Fin d) : column (S - η • D) i = column S i - η • column D i := rfl
  funext x
  simp only [total,Pi.sub_apply,Pi.smul_apply,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [face_eq,face_eq,face_eq,he,smul_sub,smul_comm _ η]

theorem combine (h : Size M w) (hr : Ramp w C φ) (hq : Rows w C φ q)
    {σ τ ρ : Field d}
    (hl : Solution M w A 0 (total S Q-total S (ideal false φ q)) σ)
    (hu : Solution M w A 0 (total S P-total S (ideal true φ q)) τ)
    (he : Solution M w 1 0 (η • total D P) ρ) :
    ∃ z : Field d, Solution M w ((2*C+1)^d*‖S‖+A+A+1) S
      (-total (S - η • D) P + total S Q) z := by
  have ht := (((hq.solution hr h S).add hl).add (hu.mul (-1))).add he
  simp only [add_zero,smul_zero,abs_neg,abs_one,one_mul,neg_one_smul] at ht
  rw [total_sub]
  have hv : total S (ideal false φ q) - total S (ideal true φ q) +
      (total S Q - total S (ideal false φ q)) +
      -(total S P-total S (ideal true φ q)) + η • total D P =
      -(total S P - η • total D P) + total S Q := by abel
  rw [hv] at ht
  exact ⟨_,ht⟩

end Milton.P9.Central
