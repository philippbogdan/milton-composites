import Milton.P8.DivergenceModes
import Milton.P8.DivergenceSplit

/-!
A sharp periodic right inverse for the divergence. Given a mean-zero
scalar field, project its multiple of the identity onto the closed
compatible fluctuations. Each frequency recovers the scalar trace.
Orthogonality then gives equality of squared norms.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace

theorem divergence_lift {d : ℕ} (_hd : 2 ≤ d) (c : Cell d) (g : X d → ℝ)
    (hg : MemLp g 2 c.avg) (hm : (∫ x, g x ∂c.avg) = 0) :
    ∃ z, strain c 0 z ∧ (∀ᵐ x ∂c.avg, trace (z x) = g x) ∧
      (∫ x, ‖z x‖^2 ∂c.avg) = (∫ x, (g x)^2 ∂c.avg) := by
  obtain ⟨z,H,y,hz,hy,he⟩ := Divergence.split_eye hg
  have htr := Divergence.trace_eq hz hy he hg hm
  refine ⟨z,hz,htr,?_⟩
  calc
    _ = ∫ x, g x ^ 2 - ⟪z x,y x⟫_ℝ ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [he,htr] with x hx ht
      rw [← sub_eq_iff_eq_add'.mpr hx,inner_sub_right,v_inner_smul_right,
        inner_eye,ht,real_inner_self_eq_norm_sq]
      ring
    _ = _ := by
      rw [integral_sub hg.integrable_sq (integrable_inner hz.1.2.1 hy.1.2.1),
        strain_stress_work hz hy,inner_zero_left,sub_zero]

end Milton.P8
