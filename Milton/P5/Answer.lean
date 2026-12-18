import Milton.P5.Residual
import Milton.Common.SquareModes

/-!
The two independent cuts have exactly the two axis traces that make
the residual vanish on all four rectangles. This contradicts the
bound obtained from a single common tree for every test, including
after convex mixing and pointwise closure.
-/
noncomputable section
namespace Milton.P5
open MeasureTheory Milton.Transport
open scoped Milton.Transport InnerProductSpace Classical

private theorem perp_eq (i : Fin 2) (f a : H 2) (c : ℝ)
    (ha : ∀ k b, k i ≠ 0 ∨ k = (0 : Freq) → ⟪a, mode k b⟫_ℝ = 0)
    (hb : ∀ k b, k i = 0 → ⟪f - Lp.const 2 volume c - a, mode k b⟫_ℝ = 0) :
    mult (perpendicular i) f = a := by
  apply mode_ext
  intro k b
  rw [mult_mode (perp_weight i)]
  by_cases hk : k = 0
  · simp only [perpendicular,ite_eq_left hk,zero_mul,ha k b (Or.inr hk)]
  by_cases hi : k i = 0
  · have he := hb k b hi
    rw [inner_sub_left,inner_sub_left,Milton.P1.constant_eq,real_inner_smul_left,
      Milton.P1.unitField_eq,mode_orthogonal _ _ _ _ (Ne.symm hk)
        (by simpa [eq_comm] using hk),mul_zero,sub_zero,sub_eq_zero] at he
    simp only [perpendicular,ite_eq_right hk,ite_eq_left hi,one_mul,he]
  · simp only [perpendicular,ite_eq_right hk,ite_eq_right hi,zero_mul,ha k b (Or.inl hi)]

theorem square_col : colX Square.chi = Square.A :=
  perp_eq 1 _ _ (11/25) Square.A_mode Square.chi_sub_A_mode

theorem square_row : rowY Square.chi = Square.B :=
  perp_eq 0 _ _ (11/25) Square.B_mode Square.chi_sub_B_mode

theorem square_miss : missField Square.measurable_s = 0 := by
  apply Lp.ext
  filter_upwards [missField_ae Square.measurable_s,Square.ae] with x hx h
  change missField Square.measurable_s x = 25*colX Square.chi x +
    75*(2*Square.chi x - 1)*rowY Square.chi x + 3 - 9*Square.chi x at hx
  rcases h with ⟨hu,hw,ha,hb,hc,_⟩
  rw [hx,square_col,square_row,ha,hb,hc]
  rcases hu with hu|hu <;> rcases hw with hw|hw <;> norm_num [hu,hw]

theorem square_outside : cellLaw ∉ closure (convexHull ℝ treeLaws) := by
  intro h
  have h₁ := axis_obstruction Square.measurable_s h
  rw [← residual_sq,square_miss,norm_zero] at h₁
  norm_num at h₁

/-- The four-rectangle counterexample for the entire conductivity law. -/
theorem answer : Answer :=
  ⟨Square.measurable_s, Square.volume_s,
    fun h => square_outside (closure_mono (subset_convexHull ℝ treeLaws) h)⟩

end Milton.P5
