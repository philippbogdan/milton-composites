import Milton.P8.Short
import Milton.P8.Inserts

/-! The compression and scalar estimates in the passage from local tests to
the claimed tensor. The retained space may have arbitrary codimension. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Filter Set Topology
open scoped InnerProductSpace

variable {d : ℕ} {A S U : Tensor d} {R : Submodule ℝ (V d)}

/-- The output stress lies in the prescribed space and the missing strain
is orthogonal to it. In particular the input and output have the same
pairing before and after eliminating the missing strain. -/
structure Compressed (A S : Tensor d) (R : Submodule ℝ (V d)) : Prop where
  symm : selfAdj S
  retained : ∀ x, S x ∈ R
  eliminated : ∀ x, x - A.inverse (S x) ∈ Rᗮ

theorem short_compressed (hA : pd A) {e : V d} (he : e ≠ 0) :
    Compressed A (short A e) (Submodule.span ℝ {e})ᗮ := by
  refine ⟨short_selfAdj hA.1 _, fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (short_perp hA he x), ?_⟩
  intro x
  rw [Submodule.orthogonal_orthogonal, short_eq_apply_adjusted,
    inverse_apply hA, adjusted, sub_sub_cancel]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem Compressed.dual_value (h : Compressed A S R) (x : V d) :
    quad A.inverse (S x) = quad S x := by
  have hz := (R.mem_orthogonal _).mp (h.eliminated x) _ (h.retained x)
  rw [inner_sub_right, real_inner_comm x (S x)] at hz
  exact (sub_eq_zero.mp hz).symm

theorem Compressed.primal_value (h : Compressed A S R) (hA : pd A) (x : V d) :
    quad A (A.inverse (S x)) = quad S x := by
  rw [inverse_quad_apply hA, h.dual_value]

theorem Compressed.psd (h : Compressed A S R) (hA : pd A) :
    Milton.Elastic.psd S := by
  refine ⟨h.symm, fun x => ?_⟩
  rw [← h.primal_value hA x]
  exact (pd_psd hA).2 _

/-- Cauchy-Schwarz in a possibly degenerate energy seminorm. -/
theorem psd_inner_sq (hU : psd U) (x y : V d) :
    ⟪x,U y⟫_ℝ ^ 2 ≤ quad U x * quad U y := by
  rcases (hU.2 y).eq_or_lt with hy | hy
  · rw [← hy, (quad_eq_zero_iff hU y).mp hy.symm]
    simp
  · have hz := hU.2 (quad U y • x + (-⟪x,U y⟫_ℝ) • y)
    rw [quad_line hU.1, quad_smul_vec, v_inner_smul_left] at hz
    apply le_of_mul_le_mul_left _ hy
    linarith

theorem psd_sum_bound (hU : psd U) {x y : V d} {a b : ℝ}
    (hx : quad U x ≤ a) (hy : quad U y ≤ b) :
    quad U (x+y) ≤ a + 2 * Real.sqrt (a*b) + b := by
  have hb := (psd_inner_sq hU x y).trans (mul_le_mul hx hy (hU.2 y) ((hU.2 x).trans hx))
  rw [quad_add_vec hU.1]
  linarith [Real.le_sqrt_of_sq_le hb]

/-- The cross term in the released loading tends to zero. The recovered
dual test bounds the very same reading from below. -/
theorem release_squeeze {ι : Type} {l : Filter ι} {B : ι → Tensor d}
    {r : ι → ℝ} {F G : V d} {t a b c : ℝ} (hr : Tendsto r l (𝓝 0))
    (hB : ∀ k, psd (B k))
    (hp : ∀ k, quad (B k) G ≤ t + r k * a)
    (he : ∀ k, quad (B k) (F-G) ≤ r k * b)
    (hq : ∀ k, t - r k * c ≤ quad (B k) F) :
    Tendsto (fun k => quad (B k) F) l (𝓝 t) := by
  have hlo : Tendsto (fun k => t - r k * c) l (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (hr.mul_const c)
  have h1 := (tendsto_const_nhds (x := t)).add (hr.mul_const a)
  have h2 := hr.mul_const b
  have hhi : Tendsto (fun k => t + r k * a +
      2 * Real.sqrt ((t + r k * a) * (r k * b)) + r k * b) l (𝓝 t) := by
    simpa using (h1.add ((h1.mul h2).sqrt.const_mul 2)).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hq fun k => ?_
  simpa only [add_sub_cancel] using psd_sum_bound (hB k) (hp k) (he k)

end Milton.P8
