import Milton.P5.Limits

/-!
The angular certificate is the squared norm of a phase-dependent
linear residual. The only mixed moment left after expansion is
the cross term of the two axis fields restricted to the marked phase.
-/
noncomputable section
namespace Milton.P5
open MeasureTheory Milton.Transport UnitAddTorus
open scoped Milton.Transport InnerProductSpace ComplexConjugate Classical

theorem mult_selfadjoint {w : Freq → ℝ} (hw : Weight w) (f g : H 2) :
    ⟪mult w f, g⟫_ℝ = ⟪f, mult w g⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← complexify_inner, ← complexify_inner,
    ← (mFourierBasis.hasSum_inner_mul_inner _ _).tsum_eq,
    ← (mFourierBasis.hasSum_inner_mul_inner _ _).tsum_eq]
  apply tsum_congr
  intro k
  rw [← inner_conj_symm (complexify (mult w f)), mult_basis hw, mult_basis hw,
    map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem perp_square (i : Fin 2) (f : H 2) :
    ⟪mult (perpendicular i) f, mult (perpendicular i) f⟫_ℝ =
      ⟪f, mult (perpendicular i) f⟫_ℝ := by
  rw [mult_selfadjoint (perp_weight i)]
  apply congrArg (fun z : H 2 => ⟪f,z⟫_ℝ)
  apply mode_ext
  intro k b
  rw [mult_mode (perp_weight i),mult_mode (perp_weight i)]
  unfold perpendicular
  split
  · simp
  · split <;> simp

theorem axes_orthogonal (f g : H 2) : ⟪colX f, rowY g⟫_ℝ = 0 := by
  have he : mult (perpendicular 1) (rowY g) = 0 := by
    apply mode_ext
    intro k b
    rw [mult_mode (perp_weight 1), rowY, mult_mode (perp_weight 0), inner_zero_left]
    by_cases h : k = 0
    · simp [h,perpendicular]
    by_cases h₁ : k 1 = 0
    · have h₀ : k 0 ≠ 0 := by
        intro h₀
        apply h
        funext i
        fin_cases i <;> assumption
      simp [perpendicular,h,h₀]
    · simp [perpendicular,h,h₁]
  rw [colX, mult_selfadjoint (perp_weight 1),he,inner_zero_right]

private theorem perp_unit (i : Fin 2) (f : H 2) :
    ⟪Milton.P1.unitField, mult (perpendicular i) f⟫_ℝ = 0 := by
  rw [real_inner_comm, Milton.P1.unitField_eq, mult_mode (perp_weight i)]
  simp [perpendicular]

theorem unit_integral (f : H 2) :
    ⟪Milton.P1.unitField, f⟫_ℝ = ∫ x : T 2, f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) (1:ℝ)] with x h
  simp only [Real.inner_apply, Milton.P1.unitField,h, Function.const_apply, one_mul]

theorem unit_unit : ⟪Milton.P1.unitField, Milton.P1.unitField⟫_ℝ = 1 := by
  rw [unit_integral]
  have hu : (∫ _x : T 2, (1:ℝ)) = 1 := by simp
  exact Eq.trans (integral_congr_ae (Lp.coeFn_const 2 volume (1:ℝ))) hu

variable {S : Set (T 2)} (hS : MeasurableSet S)

theorem mask_inner (f g : H 2) :
    ⟪f, mask hS g⟫_ℝ = ⟪mask hS f, mask hS g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hS f,mask_ae hS g] with x h₁ h₂
  rw [h₁,h₂]
  split <;> simp

theorem unit_mask (f : H 2) :
    ⟪Milton.P1.unitField, mask hS f⟫_ℝ = ⟪mark hS, f⟫_ℝ := by
  rw [unit_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hS f,mark_ae hS] with x h₁ h₂
  rw [h₁, h₂, Real.inner_apply]
  split <;> simp

def missField : H 2 :=
  (25:ℝ) • colX (mark hS) - (75:ℝ) • rowY (mark hS) + (3:ℝ) • Milton.P1.unitField +
    (150:ℝ) • mask hS (rowY (mark hS)) - (9:ℝ) • mark hS

set_option maxHeartbeats 500000 in
theorem residual_sq : ‖missField hS‖^2 = axisResidual hS := by
  let H := mark hS
  let X := colX H
  let Z := rowY H
  let R := mask hS Z
  let u := Milton.P1.unitField
  have h₁ : ⟪u,X⟫_ℝ = 0 := perp_unit 1 H
  have h₂ : ⟪u,Z⟫_ℝ = 0 := perp_unit 0 H
  have h₃ : ⟪u,H⟫_ℝ = volume.real S := by rw [unit_integral,mark_integral]
  have h₄ : ⟪H,H⟫_ℝ = volume.real S := by rw [real_inner_self_eq_norm_sq,mark_sq]
  have h₅ : ⟪X,X⟫_ℝ = ⟪H,X⟫_ℝ := perp_square 1 H
  have h₆ : ⟪Z,Z⟫_ℝ = ⟪H,Z⟫_ℝ := perp_square 0 H
  have h₇ : ⟪X,Z⟫_ℝ = 0 := axes_orthogonal H H
  have h₈ : ⟪Z,R⟫_ℝ = ⟪R,R⟫_ℝ := mask_inner hS Z Z
  have h₉ : ⟪u,R⟫_ℝ = ⟪H,Z⟫_ℝ := unit_mask hS Z
  have h₁₀ : ⟪H,R⟫_ℝ = ⟪H,Z⟫_ℝ := mark_mask hS Z
  have h₁₁ : ⟪X,R⟫_ℝ = ⟪mask hS X,R⟫_ℝ := mask_inner hS X Z
  have h₁₂ : ⟪u,u⟫_ℝ = 1 := unit_unit
  change ‖(25:ℝ) • X - (75:ℝ) • Z + (3:ℝ) • u + (150:ℝ) • R - (9:ℝ) • H‖^2 =
    9 + 27*volume.real S + 175*⟪H,X⟫_ℝ + 5175*⟪H,Z⟫_ℝ + 7500*⟪mask hS X,R⟫_ℝ
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm u X,
    real_inner_comm u Z,real_inner_comm u H,real_inner_comm u R,real_inner_comm H X,
    real_inner_comm H Z,real_inner_comm H R,real_inner_comm X Z,real_inner_comm X R,
    real_inner_comm Z R,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂]
  ring

theorem missField_ae : ∀ᵐ x : T 2, missField hS x =
    25*colX (mark hS) x + 75*(2*mark hS x - 1)*rowY (mark hS) x + 3 - 9*mark hS x := by
  let H := mark hS
  let X := colX H
  let Z := rowY H
  let R := mask hS Z
  let u := Milton.P1.unitField
  let a := (25:ℝ) • X - (75:ℝ) • Z
  let b := a + (3:ℝ) • u
  let c := b + (150:ℝ) • R
  filter_upwards [Lp.coeFn_sub c ((9:ℝ) • H), Lp.coeFn_add b ((150:ℝ) • R),
    Lp.coeFn_add a ((3:ℝ) • u), Lp.coeFn_sub ((25:ℝ) • X) ((75:ℝ) • Z),
    Lp.coeFn_smul (25:ℝ) X,Lp.coeFn_smul (75:ℝ) Z,Lp.coeFn_smul (3:ℝ) u,
    Lp.coeFn_smul (150:ℝ) R,Lp.coeFn_smul (9:ℝ) H, mask_ae hS Z, mark_ae hS,
    Lp.coeFn_const 2 (volume : Measure (T 2)) (1:ℝ)] with x hp hq hr ht
      hx hz hu hR hH hs he h₀
  change (c - (9:ℝ) • H : Milton.Transport.H 2) x = 25*X x + 75*(2*H x - 1)*Z x + 3 - 9*H x
  rw [hp,Pi.sub_apply,hq,Pi.add_apply,hr,Pi.add_apply,ht,Pi.sub_apply,hx,hz,hu,hR,hH]
  simp only [Pi.smul_apply,smul_eq_mul,u,Milton.P1.unitField,h₀,Function.const_apply,R,hs,H,he]
  split <;> ring

end Milton.P5
