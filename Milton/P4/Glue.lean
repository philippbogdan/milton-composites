import Milton.P4.Blend
import Milton.P4.StressBound

/-!
An annular transition with two lower bounds. The gradient matrix
changes by order four and the background stress has margin of order
two. Choosing the outer radius before the inner one makes the
stress change small on the whole transition region.
-/
noncomputable section
namespace Milton.P4.Patch
open Matrix Potential Set Filter Topology
open scoped Matrix.Norms.Frobenius

private theorem grad_add {f g : Vec → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (z : Vec) :
    gradientMatrix (f+g) z = gradientMatrix f z + hess g z := by
  unfold gradientMatrix
  change 1 + hess (fun y => f y + g y) z = _
  rw [hess_add hf hg, add_assoc]

private theorem grad_blend {f g η : Vec → ℝ} {c C : ℝ} {z : Vec}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hη : ContDiff ℝ 2 η)
    (hc : 0 < c) (hC : 0 < C) (hηv : η z ∈ Icc (0:ℝ) 1)
    (hη₁ : ‖z‖ * ‖fderiv ℝ η z‖ ≤ c/(14*C))
    (hη₂ : ‖z‖^2 * ‖hess η z‖ ≤ c/(14*C))
    (ha : Lower (gradientMatrix f z) (c*‖z‖^4))
    (hb : Lower (gradientMatrix (f+g) z) (c*‖z‖^4))
    (hg₀ : |g z| ≤ C*‖z‖^6) (hg₁ : ‖fderiv ℝ g z‖ ≤ C*‖z‖^5)
    (hg₂ : ‖hess g z‖ ≤ C*‖z‖^4) :
    Lower (gradientMatrix (f+η*g) z) (c/2 * ‖z‖^4) ∧
    ‖hess (f+η*g) z - hess f z‖ ≤ (C+c) * ‖z‖^4 := by
  have he := blend_error hη hg hC.le hη₁ hη₂ hg₀ hg₁
  rw [show 7 * (c/(14*C)) * C = c/2 by field_simp; ring] at he
  have he' : ContDiff ℝ 2 (η*g) := hη.mul hg
  constructor
  · have h := ha.mix hb hηv
    rw [grad_add hf hg, sub_smul, one_smul, smul_add] at h
    rw [show gradientMatrix f z - η z • gradientMatrix f z +
          (η z • gradientMatrix f z + η z • hess g z) =
          gradientMatrix f z + η z • hess g z by abel,
        show (1 - η z)*(c*‖z‖^4) + η z * (c*‖z‖^4) = c*‖z‖^4 by ring] at h
    rw [grad_add hf he']
    refine (h.sub_norm _).mono ?_
    rw [add_sub_add_left_eq_sub]
    linarith
  · change ‖hess (fun y => f y + (η*g) y) z - _‖ ≤ _
    rw [hess_add hf he', add_sub_cancel_left]
    have hs : ‖η z • hess g z‖ ≤ C * ‖z‖^4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hηv.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hηv.2).trans hg₂
    linarith only [he, hs, norm_le_norm_sub_add (hess (η*g) z) (η z • hess g z),
      mul_nonneg hc.le (pow_nonneg (norm_nonneg z) 4)]

private theorem norm_cube {z : Vec} (hz : z ∈ cube) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hz.1 i,hz.2 i⟩

private theorem blend_outside {f g η : Vec → ℝ} {c C R ρ r : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hη : ContDiff ℝ 2 η)
    (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hηv : ∀ z, η z ∈ Icc (0:ℝ) 1) (hηo : ∀ z, ρ ≤ ‖z‖ → η z = 0)
    (hη₁ : ∀ z, ‖z‖ * ‖fderiv ℝ η z‖ ≤ c/(14*C))
    (hη₂ : ∀ z, ‖z‖^2 * ‖hess η z‖ ≤ c/(14*C))
    (ha : ∀ z ∈ cube, Lower (gradientMatrix f z) (c*‖z‖^4))
    (hb : ∀ z ∈ cube, r ≤ ‖z‖ → ‖z‖ ≤ R →
      |g z| ≤ C * ‖z‖^6 ∧ ‖fderiv ℝ g z‖ ≤ C * ‖z‖^5 ∧
      ‖hess g z‖ ≤ C * ‖z‖^4 ∧ Lower (gradientMatrix (f+g) z) (c * ‖z‖^4))
    {z : Vec} (hz : z ∈ cube) (hrz : r ≤ ‖z‖) :
    Lower (gradientMatrix (f+η*g) z) (c/2 * ‖z‖^4) ∧
    ‖hess (f+η*g) z - hess f z‖ ≤ (C+c) * ρ * ‖z‖^2 := by
  rcases le_or_gt ‖z‖ ρ with hzρ|hρz
  · obtain ⟨hg₀,hg₁,hg₂,hg₃⟩ := hb z hz hrz (hzρ.trans hρR)
    obtain ⟨hl,he⟩ := grad_blend hf hg hη hc hC (hηv z) (hη₁ z) (hη₂ z) (ha z hz)
      hg₃ hg₀ hg₁ hg₂
    have hsq : ‖z‖^2 ≤ ρ := (pow_le_of_le_one (norm_nonneg z) (norm_cube hz)
      (by decide : (2:ℕ) ≠ 0)).trans hzρ
    exact ⟨hl,he.trans (by
      rw [show ‖z‖^4 = ‖z‖^2 * ‖z‖^2 by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by positivity))⟩
  · have he : f+η*g =ᶠ[𝓝 z] f := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hρz)] with x hx
      simp [hηo x (le_of_lt hx)]
    simp only [gradientMatrix, hess_congr he, sub_self, norm_zero]
    exact ⟨(ha z hz).mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),by positivity⟩


private theorem exterior_bounds {f ψ : Vec → ℝ} {α β c C M ρ r d : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρ₂ : 12*(M+C+c)*(C+c)*ρ ≤ c/2)
    (hr : 0 < r) (hdg : d ≤ c/2*r^4) (hds : d ≤ c/6*r^2) (hβ : |β-α| ≤ d)
    {z : Vec} (hz : z ∈ cube) (hrz : r ≤ ‖z‖)
    (hF : ‖hess f z‖ ≤ M) (hS : ‖stress α (gradientMatrix f z)‖ ≤ M)
    (hs : Lower (stress α (gradientMatrix f z)) (c*‖z‖^2))
    (hl : Lower (gradientMatrix ψ z) (c/2 * ‖z‖^4))
    (he : ‖hess ψ z - hess f z‖ ≤ (C+c) * ρ * ‖z‖^2) :
    ‖gradientMatrix ψ z‖ ≤ 2+(M+C+c)+2*d ∧
    Lower (gradientMatrix ψ z) d ∧ Lower (stress β (gradientMatrix ψ z)) d ∧
    ‖stress β (gradientMatrix ψ z)‖ ≤ 2+(M+C+c)+2*d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans hβ
  have hz₁ : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (norm_cube hz)
  have hG : ‖hess ψ z‖ ≤ M+C+c := by
    have hdiff := he.trans ((mul_le_of_le_one_right (by positivity) hz₁).trans
      (mul_le_of_le_one_right (by positivity) hρ₁))
    linarith only [hF,hdiff,norm_le_norm_sub_add (hess ψ z) (hess f z)]
  have hFM : ‖hess f z‖ ≤ M+C+c := by linarith
  have herr : ‖stress β (gradientMatrix ψ z) - stress α (gradientMatrix f z)‖ ≤
      2*d + c/2 * ‖z‖^2 := by
    refine (stress_change hG hFM β α).trans (add_le_add (by linarith) ?_)
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hρ₂ (by positivity)
  refine ⟨?_,hl.mono (hdg.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le hrz 4) (by positivity))), (hs.sub_norm _).mono ?_, ?_⟩
  · exact (norm_add_le _ _).trans (by linarith only [hd,hG,unit_norm_le])
  · have hdl := hds.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrz 2)
      (by positivity))
    linarith only [herr,hdl]
  · linarith only [norm_le_norm_sub_add (stress β (gradientMatrix ψ z))
        (stress α (gradientMatrix f z)), herr, hS, hC, hc,
        mul_le_of_le_one_right hc.le hz₁]

/-- All constants precede the choice of the inner correction and of β. -/
theorem glue {f : Vec → ℝ} {α c C R : ℝ}
    (hf : ContDiff ℝ 2 f) (hmatch : Match f) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R)
    (hout : ∀ z ∈ cube, Lower (gradientMatrix f z) (c*‖z‖^4))
    (hout' : ∀ z ∈ cube, Lower (stress α (gradientMatrix f z)) (c*‖z‖^2)) :
    ∃ r B d : ℝ, 0 < r ∧ r < R ∧ 1 ≤ B ∧ 0 < d ∧
      ∀ (g : Vec → ℝ) (β : ℝ), ContDiff ℝ 2 g → |β-α| ≤ d →
        (∀ z ∈ cube, r ≤ ‖z‖ → ‖z‖ ≤ R →
          |g z| ≤ C * ‖z‖^6 ∧ ‖fderiv ℝ g z‖ ≤ C * ‖z‖^5 ∧
          ‖hess g z‖ ≤ C * ‖z‖^4 ∧ Lower (gradientMatrix (f+g) z) (c * ‖z‖^4)) →
        ∃ ψ : Vec → ℝ, ContDiff ℝ 2 ψ ∧ Match ψ ∧
          (∀ z ∈ cube, ‖z‖ < r → gradientMatrix ψ z = gradientMatrix (f+g) z) ∧
          (∀ z ∈ cube, r ≤ ‖z‖ → ‖gradientMatrix ψ z‖ ≤ B ∧
            Lower (gradientMatrix ψ z) d ∧ Lower (stress β (gradientMatrix ψ z)) d ∧
            ‖stress β (gradientMatrix ψ z)‖ ≤ B) := by
  have hC₀ : 0 < C := by linarith
  have hcomp : IsCompact cube := isCompact_Icc
  obtain ⟨L,hL⟩ := hcomp.exists_bound_of_continuousOn (hess_continuous hf).continuousOn
  have hs : Continuous (fun z => stress α (gradientMatrix f z)) := by
    simp only [stress_hess]
    exact continuous_const.sub (hess_continuous hf).matrix_adjugate
  obtain ⟨K,hK⟩ := hcomp.exists_bound_of_continuousOn hs.continuousOn
  let M := max 1 (max L K)
  have hM : 1 ≤ M := le_max_left _ _
  have hML : L ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMK : K ≤ M := le_max_of_le_right (le_max_right _ _)
  let ρ := min (min R (1/2)) (c/(24*(M+C+c)*(C+c)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρR : ρ ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₁ : ρ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by norm_num : (1:ℝ)/2 < 1)
  have hρ₂ : 12*(M+C+c)*(C+c)*ρ ≤ c/2 := by
    have he : ρ ≤ c/(24*(M+C+c)*(C+c)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at he
    linarith only [he]
  obtain ⟨r,hr,hrρ,η,hη,hηv,hηi,hηo,hη₁,hη₂⟩ :=
    slow_cutoff hρ (by positivity : 0 < c/(14*C))
  let d := min (c/2*r^4) (c/6*r^2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨r,2+(M+C+c)+2*d,d,hr,hrρ.trans_le hρR,by linarith,hd,?_⟩
  intro g β hg hβ hann
  refine ⟨f+η*g,hf.add (hη.mul hg),match_blend hmatch g hρ₁ hηo,?_,?_⟩
  · intro z _ hz
    have he : f+η*g =ᶠ[𝓝 z] f+g := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with x hx
      simp [hηi x (le_of_lt hx)]
    rw [gradientMatrix,gradientMatrix,hess_congr he]
  · intro z hz hrz
    obtain ⟨hl,he⟩ := blend_outside hf hg hη hc hC₀ hρ hρR hηv hηo hη₁ hη₂ hout hann hz hrz
    exact exterior_bounds hc hC₀ hM hρ hρ₁.le hρ₂ hr (min_le_left _ _) (min_le_right _ _)
      hβ hz hrz ((hL z hz).trans hML) ((hK z hz).trans hMK) (hout' z hz) hl he

end Milton.P4.Patch
