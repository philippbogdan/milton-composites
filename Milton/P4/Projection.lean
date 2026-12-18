import Milton.P4.Variance

/-!
A negative eigenvalue real part controls the variance by the energy
of D, up to the aspect ratio and the scale of the eigenvalue.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {b t β : ℝ} {s : Sample (Label b)} {w M : CMat} {z : ℂ}

theorem Sample.Valid.Eχ (hs : s.Valid) : 0 ≤ s.E χ := hs.nonneg χ_nonneg

theorem Sample.Valid.Eχ_le (hs : s.Valid) : s.E χ ≤ 1 := by
  simpa only [E_const] using hs.mono (g := fun _ => 1) χ_le

theorem act_ip (X Y : Mat) (h : Xᵀ = X) (u v : CMat) :
    ip u (act (X*Y) v) = ip (act X u) (act Y v) := by
  simp only [ip, act, map_mul, conjTranspose_mul, cpx_adj, h, Matrix.mul_assoc]

theorem E_coreA (s : Sample (Label b)) (t : ℝ) :
    s.E (coreA t) = s.E χ • (t • (1:Mat)) -
        b⁻¹ • s.E (fun i => i.χ • i.W) + s.E (fun i => i.χ • i.D) := by
  have hx (i : Label b) :
      coreA t i = i.χ • (t • (1:Mat)) - b⁻¹ • (i.χ • i.W) + i.χ • i.D := by
    rw [coreA, Y, smul_add, smul_sub, smul_comm i.χ b⁻¹]
  rw [funext hx, E_add, E_sub, E_smul_right, E_smul]

def covTerm (s : Sample (Label b)) (i : Label b) : Mat :=
  b⁻¹ • ((i.W - s.E W) * (i.W - s.E W)) - (i.W - s.E W) * (i.D - s.E D)

theorem Layer.covTerm_eq (hs : Layer t s) (he : CoreMean s t w M) :
    s.E χ • (act (s.E (Y t)) w - M) = s.E (fun i => act (covTerm s i) w) := by
  rw [smul_sub, ← act_smul, ← he, ← act_sub, E_act]
  congr 1
  unfold covTerm
  rw [E_sub, E_smul, hs.ww_cov, hs.wd_cov, E_Y, E_coreA, smul_add, smul_sub,
      smul_comm (s.E χ) b⁻¹, smul_sub]
  abel

theorem projected_cov_bound {d : ℝ} (hb : 0 < b) (hd : 0 < d) (hz : z.re ≤ -d)
    (hw : ‖w‖ = 1) (X D : Mat) (hX : Xᵀ = X) :
    (ip (z • w) (act (b⁻¹ • (X*X) - X*D) w)).re ≤
       (3*b*‖z‖^2/d) * ‖D‖^2 := by
  rw [act_sub, act_smul, smul_ip, ip_sub, ip_smul_real, act_ip X X hX, act_ip X D hX,
    ip_self, mul_sub, Complex.sub_re]
  have h₁ : (conj z * (b⁻¹ • (↑(‖act X w‖ ^ 2) : ℂ))).re ≤
      -d*b⁻¹ * ‖act X w‖^2 := by
    simp only [Complex.mul_re, rsmul_re, rsmul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, mul_zero, sub_zero]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity))
      (sq_nonneg _)
  have h₂ : -(conj z * ip (act X w) (act D w)).re ≤
      ‖z‖ * (3 * (‖act X w‖ * ‖D‖)) := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ip_norm _ _).trans
    have h := act_norm D w
    rw [hw, mul_one] at h
    gcongr
  have aux (a u v : ℝ) : -d*b⁻¹ * a^2 + u * (3 * (a*v)) ≤ 3*b*u^2/d * v^2 := by
    field_simp
    nlinarith [sq_nonneg (2*d*a - 3*b*u*v), sq_nonneg (b*u*v)]
  linarith only [h₁, h₂, aux ‖act X w‖ ‖z‖ ‖D‖]

theorem Layer.moderate {d : ℝ} (hs : Layer t s) (hb : 0 < b)
    (hd : 0 < d) (hz : z.re ≤ -d) (hw : ‖w‖ = 1) (he : CoreMean s t w (z • w)) :
    s.E (residual t w (z • w)) ≤
      (3*b*‖z‖^2/d) * dCost s + 12 * Real.sqrt b * s.E (errorWeight t) := by
  apply (hs.variance hb (by rw [hw]; norm_num) he).trans
  apply add_le_add_left
  rw [hs.covTerm_eq he, ← E_ip, ← E_re]
  have aux (i : Label b) :
      (ip (z • w) (act (covTerm s i) w)).re ≤
       (3*b*‖z‖^2/d) * ‖i.D - s.E D‖^2 :=
    projected_cov_bound hb hd hz hw _ _ (by rw [transpose_sub, symm, E_symm])
  refine (hs.laws.valid.mono aux).trans ?_
  rw [E_mul, Sample.variance]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

theorem CoreMean.off (he : CoreMean s t w M) :
    (act (s.E (Y t)) w - M) = s.E (fun i =>
      (1-i.χ) • (act (Y t i) w - M)) := by
  have hx (i : Label b) : (1-i.χ) • (act (Y t i) w - M) =
      act (Y t i) w - M - (act (coreA t i) w - i.χ • M) := by
    rw [sub_smul, one_smul, smul_sub, coreA, act_smul]
  simp only [hx, E_sub, E_act, E_const, E_smul_right]
  rw [he, sub_self, sub_zero]

theorem Layer.from_off {F : Label b → ℝ} (hs : Layer t s)
    (hb : 0 < b) (hw : ‖w‖ ≤ 2) (he : CoreMean s t w M)
    (hoff : ∀ i : Label b, (ip M (act (Y t i) w - M)).re ≤ F i)
    (hF : ∀ i, 0 ≤ F i) :
    s.E (residual t w M) ≤
      s.E (fun i => (1-i.χ)*F i) + 12 * Real.sqrt b * s.E (errorWeight t) := by
  apply (hs.variance hb hw he).trans
  apply add_le_add_left
  rw [he.off, ip_smul_real, rsmul_re, ← E_ip, ← E_re]
  have hu := hs.laws.valid
  have ha (i : Label b) : 0 ≤ 1-i.χ := sub_nonneg.mpr i.χ_le
  apply (mul_le_mul_of_nonneg_left (hu.mono (g := fun i => (1-i.χ)*F i)
    (fun i => by rw [ip_smul_real, rsmul_re]
                 exact mul_le_mul_of_nonneg_left (hoff i) (ha i))) hu.Eχ).trans
  exact mul_le_of_le_one_left (hu.nonneg fun i => mul_nonneg (ha i) (hF i)) hu.Eχ_le

end Milton.P4
