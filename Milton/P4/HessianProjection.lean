import Milton.P4.Hessian
import Milton.P4.Symmetry

/-!
A symmetric array of gradient columns is the columnwise projection of
its trace times the identity. The trace may include a constant, which
the gradient projection removes.
-/

noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace

private theorem trace_projection (v : Ix → W) (hv : ∀ i, v i ∈ G)
    (hs : ∀ i j, v i j = v j i) (i : Ix) :
    G.starProjection (axis i (∑ j, v j j)) = v i := by
  have hz : axis i (∑ j, v j j) - v i ∈ Gᗮ := by
    unfold G
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, rfl⟩ := hu
      rw [inner_sub_right, sub_eq_zero, inner_axis, PiLp.inner_apply]
      change ⟪(k i : ℂ) • mode k, ∑ j, v j j⟫_ℂ =
        ∑ j, ⟪(k j : ℂ) • mode k, v i j⟫_ℂ
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨c, hc⟩ := Potential.gradient_symbol (hv j) k
      rw [hs i j, inner_smul_left, inner_smul_left, hc i, hc j, map_intCast, map_intCast]
      ring
    | zero => exact inner_zero_left _
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  have he := G.starProjection_apply_eq_zero_iff.mpr hz
  rwa [map_sub, Submodule.starProjection_eq_self_iff.mpr (hv i), sub_eq_zero] at he

theorem hessian_projection {A : T → Potential.Mat} (hs : ∀ x, (A x).IsSymm)
    (v : Ix → W) (hv : ∀ i, v i ∈ G) (hr : ∀ i, Potential.Represents A i (v i))
    (τ : H) (ht : ∀ᵐ x : T, τ x = ((A x).trace : ℂ)) (i : Ix) :
    G.starProjection (axis i τ) = v i := by
  have hsym (i j : Ix) : v i j = v j i := by
    apply Lp.ext
    filter_upwards [hr i j, hr j i] with x hx hy
    rw [hx, hy, (hs x).apply i j]
  have hτ : τ = ∑ j, v j j := by
    apply Lp.ext
    rw [Fin.sum_univ_three]
    filter_upwards [ht, hr 0 0, hr 1 1, hr 2 2, Lp.coeFn_add (v 0 0) (v 1 1),
      Lp.coeFn_add (v 0 0 + v 1 1) (v 2 2)] with x h h₀ h₁ h₂ h' h''
    rw [h, h'', Pi.add_apply, h', Pi.add_apply, h₀, h₁, h₂]
    simp [Matrix.trace, Fin.sum_univ_three]
  rw [hτ, trace_projection v hv hsym]

end Milton.P4
