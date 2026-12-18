import Milton.Common.SmoothApprox
import Milton.P8.Dual
import Milton.P8.RimBound

/-!
# Control of the trial energies

A one-sided quadratic estimate suffices for simultaneous smoothing.
It holds on arbitrary fixed measurable subsets of a period. We also
record the exact cost of adding a small amount of material where the
trial density has a uniform bound.
-/

noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

variable {d : ℕ} {D : Tensor d} {c : Cell d} {F : V d} {z : Field d}
  {k : ℕ → X d → ℝ} {ε : ℝ}

theorem qPerturb (hD : psd D) (x y : V d) {t : ℝ} (ht : 0 < t) :
    quad D (x + y) ≤ (1+t) * quad D x + ((1 + t⁻¹)*‖D‖) * ‖y‖^2 := by
  have h := hD.2 (t • x - y)
  rw [quad_sub_vec hD.1, quad_smul_vec, v_inner_smul_left] at h
  rw [quad_add_vec hD.1]
  calc
    _ ≤ (1+t) * quad D x + (1+t⁻¹) * quad D y := by
      apply le_of_mul_le_mul_left _ ht
      have ht' : t * (1+t⁻¹) = t+1 := by rw [mul_add, mul_one, mul_inv_cancel₀ ht.ne']
      rw [mul_add t ((1+t)*_), ← mul_assoc t (1+t⁻¹), ht']
      linarith
    _ ≤ _ := by
      rw [mul_assoc (1 + t⁻¹)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (qBound D y)) (by positivity))

theorem qCompare (hD : psd D) {y : Field d}
    (hz : MemLp z 2 c.avg) (hy : MemLp y 2 c.avg) (S : Set (X d)) {t : ℝ}
    (ht : 0 < t) :
    (∫ x in S, quad D (y x) ∂c.avg) ≤
      (1+t) * (∫ x in S, quad D (z x) ∂c.avg) +
      ((1+t⁻¹)*‖D‖) * ∫ x, ‖y x - z x‖^2 ∂c.avg := by
  let B := (1+t⁻¹)*‖D‖
  have hi : Integrable (fun x => ‖y x - z x‖^2) c.avg :=
    ((hy.sub hz).norm).integrable_sq
  have hj := (integrable_quad D hz).const_mul (1+t)
  calc
    _ ≤ ∫ x in S, (1+t)*quad D (z x) + B*‖y x-z x‖^2 ∂c.avg := by
      apply integral_mono (integrable_quad D hy).integrableOn (hj.add (hi.const_mul B)).integrableOn
      intro x
      have hh := qPerturb hD (z x) (y x - z x) ht
      rw [add_comm (z x), sub_add_cancel] at hh
      exact hh
    _ ≤ _ := by
      rw [integral_add hj.integrableOn (hi.const_mul B).integrableOn,
        integral_const_mul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity))

theorem smoothed_cost (h : Smoothing c.lattice k) (hD : psd D) (hz : atMean c F z)
    (S : Set (X d)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in S, quad D (convField c.lattice (k n) z x) ∂c.avg) ≤
      (∫ x in S, quad D (z x) ∂c.avg) + ε := by
  let q := ∫ x in S, quad D (z x) ∂c.avg
  have hq : Tendsto (fun t : ℝ => t*q) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.mul_const q
  obtain ⟨t,ht',ht⟩ := ((hq.eventually (gt_mem_nhds (half_pos hε))).and
    self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht
  let B := (1+t⁻¹)*‖D‖
  have he : Tendsto (fun n => B * ∫ x, ‖convField c.lattice (k n) z x - z x‖^2 ∂c.avg)
      atTop (𝓝 0) := by simpa using (h.field_approx hz).const_mul B
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with n hn
  refine (qCompare hD hz.2.1 (memLp_continuous c (h.field_smooth hz n).continuous) S ht0).trans ?_
  change (1+t)*q + B * (∫ x, ‖convField c.lattice (k n) z x - z x‖^2 ∂c.avg) ≤ q+ε
  change t * q < ε/2 at ht'
  linarith

end Milton.P8.Rim
