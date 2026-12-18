import Milton.P4.CompletePatch
import Milton.P4.InnerChoice
import Milton.P4.OuterChoice

/-!
# Uniform costs and the gain on the central cube
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Potential Set
open scoped Matrix.Norms.Frobenius

def expense : ℝ := 16 * (1+34/slope)

theorem expense_four : 4 ≤ expense := by
  have hs := slope_bounds.1
  unfold expense
  linarith only [show 0 ≤ 34/slope by positivity]

variable {δ b B d D q η : ℝ} {ψ : Vec → ℝ}

private theorem gain_bound (_hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : expense ≤ D) (hη : η ≤ (δ^4)^4) (hq : q ≤ -d*δ^2) :
    (δ^4)^2*q/4 + 4*δ^4*η ≤ D*δ^16 - d/4*δ^10 := by
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ (δ^4)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hη (show 0 ≤ 4*δ^4 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (expense_four.trans hD) (show 0 ≤ δ^16 by positivity)
  have h₄ : δ^20 ≤ δ^16 := pow_le_pow_of_le_one hδ.le hδ' (by decide)
  linarith only [h₁,h₂,h₃,h₄]

theorem choices (h : Complete B d δ (δ^4) η ψ)
    (hd : 0 < d) (hd' : d ≤ 1) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : expense ≤ D) (hη : 0 ≤ η) (he : η ≤ tolerance b) (he' : tolerance b ≤ (δ^4)^4)
    (hκ : δ^4 ≤ 1/16) (hκ' : 3*δ^4*B ≤ d) (hκ'' : 3*δ^4*B ≤ 1/2)
    (hb : 2*b ≤ d/4*δ^4) :
    ∀ z ∈ cube, ∃ s : Sample Mat,
      Mixture (gradientMatrix ψ z) s ∧
      ‖s.E id - δ^4 • stress (a^2-δ^2) (gradientMatrix ψ z)‖ ≤ tolerance b ∧
      2*b ≤ (s.E id).trace ∧ (s.E id).trace ≤ 1/2 ∧
      s.E Milton.P4.area ≤ D*δ^16 ∧
      (‖z‖ < d/4*δ → s.E Milton.P4.area ≤ D*δ^16 - d/4*δ^10) := by
  intro z hz
  have ht : 0 < δ^4 := by positivity
  have hs : (gradientMatrix ψ z).IsSymm :=
    Matrix.isSymm_one.add (hess_symm h.smooth z)
  rcases (h.estimates z hz).2 with ⟨hn,h₁,h₂,h₃⟩|⟨q,⟨hq,e,hf,g,_,hg,hg',hs',hn,hp⟩,hx⟩
  · obtain ⟨s,hm,hu,hu₁,hu₂,ha⟩ := outer_choice hs hd hB h₁ h₂ h₃ ht hκ' hκ''
    have hD' : 0 ≤ D := by linarith only [expense_four,hD]
    refine ⟨s,hm,?_,?_,hu₂,?_,?_⟩
    · rw [hu,sub_self,norm_zero]
      exact hη.trans he
    · linarith only [hb,hu₁,mul_pos hd ht]
    · rw [ha]; positivity
    · intro hlt
      linarith only [hn,hlt,mul_pos hd hδ]
  · obtain ⟨s,hm,hu,hu₁,hu₂,ha,ha'⟩ :=
      inner_choice hf slope_bounds.1 ht hκ hη (he.trans he') hq hg' hs' hn hp
    rw [hg]
    refine ⟨s,hm,hu.trans he,?_,hu₂,?_,?_⟩
    · linarith only [hb,hu₁,mul_le_mul_of_nonneg_right hd' ht.le,ht]
    · apply ha.trans
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right hD (by positivity)
    · intro hlt
      have hneg := hx (by linarith only [hlt,mul_pos hd hδ])
      exact (ha' (hneg.trans (by nlinarith only [mul_pos hd (sq_pos_of_pos hδ)]))).trans
        (gain_bound hd hδ hδ' hD (he.trans he') hneg)

end Milton.P4.Patch.Profile
