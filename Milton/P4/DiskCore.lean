import Milton.P4.PencilRoots
import Milton.P4.Projection
import Milton.P4.TraceSpectrum

/-!
The core test is homogeneous in its mass. No division by a
conditional mean is needed when applying the stopping principle.
-/
noncomputable section
namespace Milton.P4

open Matrix Label Sample
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {b t β : ℝ} {s : Sample (Label b)} {z : ℂ}

def coreData (t : ℝ) (i : Label b) : ℝ × Mat := (i.χ, coreA t i)

def coreDet (q : ℝ × Mat) (z : ℂ) : ℂ :=
  ((q.1 : ℂ) • (z • (1:CMat)) + cpx q.2).det

theorem core_family : Family 3 (fun q => |q.1|^3) coreDet := by
  refine ⟨?_, by fun_prop, fun _ => by positivity, ?_, ?_⟩
  · unfold coreDet
    apply Continuous.matrix_det
    have hc := continuous_cpx
    fun_prop
  · intro q hp
    have hn : q.1 ≠ 0 := by intro hz; simp [hz] at hp
    have hs (z : ℂ) : coreDet q z =
        (q.1:ℂ)^3 * shiftDet ((q.1:ℂ)⁻¹ • cpx q.2) z := by
      have hq : (q.1:ℂ) ≠ 0 := by exact_mod_cast hn
      have he := Matrix.det_smul (z • (1:CMat) + (q.1:ℂ)⁻¹ • cpx q.2) (q.1:ℂ)
      rw [Fintype.card_fin, smul_add, smul_smul (q.1:ℂ) (q.1:ℂ)⁻¹,
        mul_inv_cancel₀ hq, one_smul] at he
      exact he
    obtain ⟨a,ha⟩ := shift_factors ((q.1:ℂ)⁻¹ • cpx q.2)
    refine ⟨a,fun z => ?_⟩
    rw [hs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ha, one_mul]
  · intro q he z w
    have hn : q.1 = 0 := by simpa using he
    simp [coreDet,hn]

theorem core_probe (he : coreDet (s.E (coreData t)) z = 0) :
    ∃ w : CMat, ‖w‖ = 1 ∧ CoreMean s t w ((-z) • w) := by
  unfold coreData coreDet at he
  rw [E_pair] at he
  obtain ⟨w,hw,hv⟩ := probe_exists _ he
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul] at hv
  refine ⟨w,hw,?_⟩
  rw [CoreMean, act, neg_smul, smul_neg]
  rw [Complex.coe_smul, add_comm, add_eq_zero_iff_eq_neg] at hv
  exact hv

theorem eig_work (z : ℂ) (t : ℝ) {w : CMat} (hw : ‖w‖ = 1) :
    (ip ((-z) • w) (t • w)).re = -z.re * t := by
  rw [ip_smul_real, rsmul_re, smul_ip, ip_self, hw]
  simp [mul_comm]

theorem Balanced.core_clear (h : Balanced t s) (hb : 0 < b) (hb' : b ≤ 1/2)
    (ht : 1/3 < t) (herr : s.E (errorWeight t) ≤ 8)
    (hz : 1000*Real.sqrt b < z.re) :
    coreDet (s.E (coreData t)) z ≠ 0 := by
  intro he
  obtain ⟨w,hw,hm⟩ := core_probe he
  have hu := h.layer.variance hb (by rw [hw]; norm_num) hm
  rw [h.y, h.frac, act_smul, act_one, ip_smul_real, rsmul_re, ip_sub,
    Complex.sub_re, eig_work z t hw, ip_self_re] at hu
  have hz' : 0 < z.re := lt_of_le_of_lt (by positivity) hz
  have hf : 1/6 < (1-b)*t := by
    have hx := mul_le_mul_of_nonneg_right hb' (by linarith : 0 ≤ t)
    linarith [ht]
  have hn := h.valid.nonneg (residual_nonneg t w ((-z) • w))
  linarith only [hu, hn, mul_lt_mul_of_pos_right hf hz',
    mul_nonneg (by linarith : 0 ≤ 1-b) (sq_nonneg ‖(-z) • w‖), hz, Real.sqrt_nonneg b,
    mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg b)]

end Milton.P4
