import Milton.P4.Variance
import Milton.P4.TailY

/-!
A second complex test detects large positive eigenvalues of W.
The error contains the energy of D only with an extra factor b²
on the core. A uniform bound for the full energy alone would not
suffice in the last step of the argument.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {b t β : ℝ} {s : Sample (Label b)} {z : ℂ}

def pencil (z : ℂ) (i : Label b) : CMat :=
  z • (1:CMat) - cpx i.W + ((b:ℂ) / (1+z)) • cpx i.D

def pencilFlux (t : ℝ) (z : ℂ) (i : Label b) : CMat :=
  z^2 • (1:CMat) + (z-(b:ℂ)*t) • cpx i.Z + (b:ℂ) • cpx (J t i)

def pencilErr (t : ℝ) (z : ℂ) (i : Label b) : CMat :=
  -((b:ℂ)*t) • cpx i.W - (b:ℂ)^2 • cpx i.D +
    ((b:ℂ) * (z/(1+z)) * (1-i.χ)) • cpx i.D

theorem one_add_re_le (z : ℂ) : 1 + z.re ≤ ‖1+z‖ := by
  simpa using Complex.re_le_norm (1+z)

theorem one_add_pos (hz : 0 < z.re) : 1 ≤ ‖1+z‖ := by
  linarith [one_add_re_le z]

theorem one_add_ne (hz : 0 < z.re) : 1 + z ≠ 0 :=
  norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one (one_add_pos hz)).ne'

theorem ratio_bound (hz : 0 < z.re) : ‖z/(1+z)‖ ≤ 2 := by
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_add_pos hz))]
  have h := norm_sub_le (1+z) 1
  rw [add_sub_cancel_left, norm_one] at h
  linarith [one_add_pos hz]

theorem pencil_eq (hb : 0 < b) (t : ℝ) (hz : 0 < z.re) (i : Label b) :
    (z+i.χ) • pencil z i = pencilFlux t z i + pencilErr t z i := by
  have hz' := one_add_ne hz
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  ext j k
  simp only [pencil, pencilFlux, pencilErr, J, Z, Y, map_sub, map_add, cpx_smul, map_one,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  field_simp
  ring

theorem pencilErr_norm (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 < z.re) (i : Label b) :
    ‖pencilErr t z i‖^2 ≤ 12*b^2 * offWeight i := by
  have hn : ‖pencilErr t z i‖ ≤
      b*‖i.W‖ + b^2*‖i.D‖ + 2*b*(1-i.χ)*‖i.D‖ := by
    unfold pencilErr
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [norm_smul, norm_neg, norm_mul, norm_smul, norm_pow, norm_cpx, norm_cpx,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hb, abs_of_nonneg ht]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb.le ht')
        (norm_nonneg _)) le_rfl
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr i.χ_le), norm_cpx, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ratio_bound hz) hb.le) (sub_nonneg.mpr i.χ_le)) (norm_nonneg _)
  have aux (x y a : ℝ) : (x+y+2*a)^2 ≤ 12*(x^2+y^2+a^2) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-2*a), sq_nonneg (y-2*a),
      sq_nonneg x, sq_nonneg y]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  rw [mul_assoc 2, mul_assoc 2]
  apply le_trans (aux _ _ _)
  rw [offWeight, offD]
  have hχ := i.χ_sq
  have h₁ : (1-i.χ)^2 = 1-i.χ := by linarith
  apply le_of_eq
  linear_combination 12*b^2*‖i.D‖^2*h₁

theorem Layer.pencil_work (hs : Layer t s) (z : ℂ) :
    s.WorkC (pencil z) (pencilFlux t z) := by
  have hl := hs.laws
  have hW : s.WorkC (fun i => cpx i.W) (pencilFlux t z) :=
    ((WorkC.const_right _ _ _).add_right
      (hl.wz.complexify.smul_right _)).add_right (hl.wj.complexify.smul_right _)
  have hD : s.WorkC (fun i => cpx i.D) (pencilFlux t z) :=
    ((WorkC.const_right _ _ _).add_right
      (hl.dz.complexify.smul_right _)).add_right (hl.dj.complexify.smul_right _)
  exact ((WorkC.const_left _ _ _).sub_left hW).add_left (hD.smul_left _)

theorem pencil_point (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 < z.re) (i : Label b) (w : CMat) (hw : ‖w‖ = 1) :
    z.re^2 * ‖pencil z i * w‖^2 ≤
      2*z.re * (ip (pencil z i * w) (pencilFlux t z i * w)).re +
      108*b^2 * offWeight i := by
  have he : pencilFlux t z i = (z+i.χ) • pencil z i - pencilErr t z i := by
    rw [pencil_eq hb t hz, add_sub_cancel_right]
  let A := pencil z i * w
  let E := pencilErr t z i * w
  have hE : ‖E‖^2 ≤ 12*b^2 * offWeight i := by
    have h := Matrix.frobenius_norm_mul (pencilErr t z i) w
    rw [hw, mul_one] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (pencilErr_norm hb ht ht' hz i)
  rw [he, sub_mul, Matrix.smul_mul, ip_sub, ip_smul, ip_self,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.ofReal_re, mul_zero, sub_zero]
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ip_abs A E)) hz.le
  have h₂ := mul_nonneg (mul_nonneg hz.le i.χ_nonneg) (sq_nonneg ‖A‖)
  change z.re^2 * ‖A‖^2 ≤ 2*z.re*((z.re+i.χ)*‖A‖^2 - (ip A E).re) + _
  linarith only [hE, h₁, h₂, sq_nonneg (z.re*‖A‖ - 3*‖E‖)]

theorem Layer.pencil_le (hs : Layer t s) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 < z.re) {w : CMat} (hw : ‖w‖ = 1) (he : s.E (pencil z) * w = 0) :
    z.re^2 * s.E (fun i => ‖pencil z i * w‖^2) ≤
      108*b^2 * s.E offWeight := by
  have h := hs.laws.valid.mono fun i => pencil_point hb ht ht' hz i w hw
  rw [E_mul, E_add, E_mul, E_re, (hs.pencil_work z).probe w, he, zero_ip, Complex.zero_re,
    mul_zero, zero_add, E_mul] at h
  exact h

end Milton.P4
