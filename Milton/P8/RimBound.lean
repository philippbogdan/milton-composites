import Milton.P8.Work

/-! Enlargement of the cost of a trial with bounded density. -/
noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

theorem qBound (D : Tensor d) (x : V d) : |quad D x| ≤ ‖D‖ * ‖x‖^2 := by
  calc
    |quad D x| ≤ ‖x‖ * ‖D x‖ := abs_real_inner_le_norm x (D x)
    _ ≤ ‖x‖ * (‖D‖ * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem qBound_of_norm (D : Tensor d) {x : V d} {B : ℝ} (h : ‖x‖ ≤ B) :
    quad D x ≤ ‖D‖ * B^2 :=
  (le_abs_self _).trans ((qBound D x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (norm_nonneg D)))

theorem enlarge_cost {μ : Measure (X d)} {f : X d → ℝ} {B : ℝ} {S T : Set (X d)}
    (hst : S ⊆ T) (hm : MeasurableSet T) (hT : μ T ≠ ⊤)
    (hi : IntegrableOn f T μ) (hB : ∀ x ∈ T, f x ≤ B) :
    (∫ x in T, f x ∂μ) ≤ (∫ x in S, f x ∂μ) + B * (μ.real T - μ.real S) := by
  have hc : IntegrableOn (fun _ => B) T μ := integrableOn_const hT
  have h : (∫ x in S, B - f x ∂μ) ≤ ∫ x in T, B - f x ∂μ := by
    apply setIntegral_mono_set (hc.sub hi)
    · filter_upwards [ae_restrict_mem hm] with x hx
      exact sub_nonneg.mpr (hB x hx)
    · exact Eventually.of_forall fun _ hx => hst hx
  rw [integral_sub (hc.mono_set hst) (hi.mono_set hst), integral_sub hc hi,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h
  linarith

end Milton.P8.Rim
