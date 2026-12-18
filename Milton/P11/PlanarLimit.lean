import Milton.P11.ChargeBalance
import Milton.P8.IncompressibleComparison

/-!
# From a finite-bulk sheet to an incompressible one

Hold the geometry fixed. A complementary minimizer gives the lower
bound. The upper bound uses the general uniform correction at finite
bulk with no assumption of primal attainment.
-/
noncomputable section
namespace Milton.P11.Transfer
open Milton.Elastic Milton.Porous Milton.P8 MeasureTheory Set Filter
open scoped InnerProductSpace

variable {c : Cell 2} {F H : V 2} {y : Field 2} {t s K μ : ℝ}

theorem quad_dilatation (s : ℝ) (F : V 2) :
    quad (iso 2 0 s) F = 2*s*charge F := by
  rw [(iso_isotropic ..).2,charge]
  norm_num only
  ring

theorem trace_image (s : ℝ) (F : V 2) : trace (iso 2 0 s F) = 0 := by
  rw [← eye_inner,(iso_isotropic ..).1,(iso_isotropic ..).apply_eye,mul_zero,zero_smul,
    inner_zero_left]

theorem image_norm (s : ℝ) (F : V 2) :
    ⟪iso 2 0 s F,iso 2 0 s F⟫_ℝ = 2*s*quad (iso 2 0 s) F := by
  rw [← (iso_isotropic ..).1,(iso_isotropic ..).apply_shear (trace_image _ _),
    tensor_inner_smul_right]
  rfl

theorem lower (h : response c .void reference (iso 2 0 t)) (ht : 0 < t)
    (hs : 0 < s) (he : s*(1+t) = 2*t) (F : V 2) {z : Field 2} (hz : Trial c F z) :
    quad (iso 2 0 s) F ≤ 2*cost c z := by
  obtain ⟨y,hy,hc⟩ := (least h ht hs he (trace_image s F)).1
  have hb := cost_lower hz (show stress c (iso 2 0 s F) y from hy.1) (1/2)
  rw [dual_work (p := .void) hz.1 hy,← hc,image_norm,
    show 2*s*quad (iso 2 0 s) F / s = 2*quad (iso 2 0 s) F by field_simp] at hb
  unfold quad at hb ⊢
  linarith

theorem soft_upper (h : response c .void reference (iso 2 0 t)) (ht : 0 < t)
    (hs : 0 < s) (he : s*(1+t) = 2*t) (F : V 2) (hK : 0 < K) {A : Tensor 2}
    (hA : response c .void (iso 2 K 1) A) :
    quad A F ≤ quad (iso 2 0 s) F := by
  obtain ⟨y,hy,hq⟩ := dual_exists (iso_pd _ hK one_pos) hA F
  have hH := trace_zero h hy
  have hl := (least h ht hs he hH).2 (show _ ∈ _ from ⟨y,hy,rfl⟩)
  have hb : ⟪A F,A F⟫_ℝ ≤ 2*s*quad A F := by
    have hc := (pressure_cost hK hy).trans_eq hq
    rw [div_le_iff₀ hs] at hl
    linarith [mul_le_mul_of_nonneg_right hc hs.le]
  have hu := dev_fenchel hH F (2*s)
  rw [real_inner_comm F (A F)] at hu
  rw [quad_dilatation]
  unfold quad at hb ⊢
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  linarith

theorem convert (hf : 0 < c.frac) (hf' : c.frac < 1)
    (h : response c .void reference (iso 2 0 t)) (ht : 0 < t)
    (hs : 0 < s) (he : s*(1+t) = 2*t) (hμ : 0 < μ) :
    incompressible c μ 0 (μ*s) := by
  refine ⟨iso 2 0 (μ*s),iso_isotropic ..,fun F => ?_⟩
  have hscale : quad (iso 2 0 (μ*s)) F = μ * quad (iso 2 0 s) F := by
    rw [quad_dilatation,quad_dilatation]; ring
  rw [hscale]
  constructor
  · rintro _ ⟨z,hz,htz,rfl⟩
    have hl := mul_le_mul_of_nonneg_left (lower h ht hs he F ⟨hz,htz⟩) hμ.le
    rw [integral_const_mul]
    unfold cost at hl
    linarith
  · intro r hr
    have hu : Hard.value c 1 F ≤ quad (iso 2 0 s) F :=
      Hard.of_finite le_rfl hf hf' one_pos (fun _ hK _ hA => soft_upper h ht hs he F hK hA)
    rw [← div_le_iff₀' hμ]
    refine le_trans ((Hard.glb le_rfl hf hf' one_pos F).2 ?_) hu
    rintro _ ⟨z,hz,rfl⟩
    rw [div_le_iff₀' hμ,Hard.cost,integral_const_mul]
    have hh := hr (show _ ∈ _ from ⟨z,hz.1,hz.2,rfl⟩)
    rw [integral_const_mul] at hh
    linarith

end Milton.P11.Transfer
