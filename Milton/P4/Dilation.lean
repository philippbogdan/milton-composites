import Milton.P4.Mixing
import Milton.P3.Galerkin

/-!
A high-frequency copy restricted to a fixed measurable region loses
arbitrarily little gradient or divergence compatibility, provided the
constant mode is removed. The phases of the copies are arbitrary.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set UnitAddTorus
open scoped Topology Classical Milton.P6 InnerProductSpace

variable {S : Set T} (hS : MeasurableSet S) (t : ℕ → T)

private theorem pass_to_closure (P : W →L[ℂ] W) (hp : ∀ v, ‖P v‖ ≤ ‖v‖)
    (L : W →L[ℂ] W) {V : Set W} (ht : ∀ v ∈ V,
      Tendsto (fun n => P (copies hS (t n) n v)) atTop (𝓝 (L v)))
    (v : W) (hv : v ∈ (Submodule.span ℂ V).topologicalClosure) :
    Tendsto (fun n => P (copies hS (t n) n v)) atTop (𝓝 (L v)) := by
  let B := {v : W | Tendsto (fun n => P (copies hS (t n) n v)) atTop (𝓝 (L v))}
  have hc : IsClosed B := by
    have hl (n : ℕ) : LipschitzWith 1 (fun v => P (copies hS (t n) n v)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro v w
      simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
      exact (hp _).trans (copies_le hS _ _ _)
    exact (LipschitzWith.uniformEquicontinuous _ _ hl).equicontinuous.isClosed_setOfPred_tendsto
      L.continuous
  have hs : (Submodule.span ℂ V : Set W) ⊆ B := by
    intro u hu
    change u ∈ Submodule.span ℂ V at hu
    change Tendsto _ _ _
    induction hu using Submodule.span_induction with
    | mem u hu => exact ht _ hu
    | zero => simp
    | add u v _ _ hu hv => simpa only [map_add] using hu.add hv
    | smul a u _ hu => simpa only [map_smul] using hu.const_smul a
  exact closure_minimal hs hc hv

theorem copies_grad {v : W} (hv : v ∈ G) :
    Tendsto (fun n => Gᗮ.starProjection (copies hS (t n) n v)) atTop (𝓝 0) := by
  refine pass_to_closure hS t _ Gᗮ.norm_starProjection_apply_le 0 ?_ v hv
  rintro _ ⟨k, rfl⟩
  have he (n : ℕ) :
      copies hS (t n) n (WithLp.toLp 2 fun i => (k i:ℂ) • mode k) =
        polar k (tile hS (t n) n (mode k)) := by
    apply PiLp.ext
    intro i
    rw [polar_apply]
    exact map_smul (tile hS (t n) n) _ _
  simp only [he]
  exact tile_test hS t polarTest polarTest_mode k

private def avgBlock (S : Set T) : W →L[ℂ] W :=
  ∑ i, (innerSL ℂ (axis i (mode 0))).smulRight (axis i (mask S))

private theorem avgBlock_apply (S : Set T) (v : W) :
    avgBlock S v = block S (mean v) := by
  rw [avgBlock, sum_apply, ← sum_axis (block S (mean v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ← mean_inner]
  exact (map_smul (axis i) _ _).symm

private theorem current_wave {k : Fin 3 → ℤ} (hk : k ≠ 0) {a : Vec3}
    (ha : ∑ j, (k j:ℂ) * a j = 0) :
    Tendsto (fun n => G.starProjection (vecField a (tile hS (t n) n (mode k))))
      atTop (𝓝 0) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have hc : (k i:ℂ) ≠ 0 := by exact_mod_cast hi
  have hs (u : H) :
      (∑ j, a j • skew i j k u) = (k i:ℂ) • vecField a u := by
    have he : vecField a u = ∑ j, a j • axis j u := by
      rw [← sum_axis (vecField _ _)]
      exact Finset.sum_congr rfl fun j _ => map_smul (axis j) _ _
    have ha' : ∑ j, a j * (k j:ℂ) = 0 := by simpa only [mul_comm] using ha
    simp only [skew_apply, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ha', zero_smul, sub_zero, he, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have ht (j : Fin 3) :
      Tendsto (fun n => G.starProjection (a j • skew i j k (tile hS (t n) n (mode k))))
        atTop (𝓝 0) := by
    simp only [map_smul]
    have ht : Tendsto (fun n => G.starProjection (skew i j k (tile hS (t n) n (mode k))))
        atTop (𝓝 0) := tile_test hS t (skewTest i j) (skewTest_mode i j) k
    simpa only [smul_zero] using ht.const_smul (a j)
  have h := tendsto_finsetSum Finset.univ (fun j _ => ht j)
  simp only [← map_sum, hs, Finset.sum_const_zero] at h
  simpa only [map_smul,inv_smul_smul₀ hc,smul_zero] using h.const_smul (k i:ℂ)⁻¹

private theorem balanced_wave (k : Fin 3 → ℤ) (a : Vec3)
    (ha : ∑ j, (k j:ℂ) * a j = 0) :
    Tendsto (fun n => G.starProjection
      (copies hS (t n) n (P3.embed (P3.wave k a)))) atTop
      (𝓝 (G.starProjection (avgBlock S (P3.embed (P3.wave k a))))) := by
  have he : P3.embed (P3.wave k a) = vecField a (mode k) := by
    apply PiLp.ext
    exact P3.embed_wave k a
  have hm (i : Fin 3) : mean (vecField a (mode k)) i = a i * ⟪mode 0, mode k⟫_ℂ := by
    rw [mean_inner, ← inner_conj_symm, inner_axis, inner_conj_symm]
    exact inner_smul_right _ _ _
  simp only [he, copies_vecField, avgBlock_apply]
  by_cases hk : k = 0
  · subst k
    have h0 : mean (vecField a (mode 0)) = a := by
      funext i
      simp [hm, inner_self_eq_norm_sq_to_K, mode_norm]
    simp only [h0, tile_zero, block]
    exact tendsto_const_nhds
  · have h0 : block S (mean (vecField a (mode k))) = 0 := by
      apply PiLp.ext
      intro j
      change mean (vecField a (mode k)) j • mask S = 0
      rw [hm, mode_inner (Ne.symm hk), mul_zero, zero_smul]
    rw [h0, map_zero]
    exact current_wave hS t hk ha

/-- Constant modes must be removed before divergence-free currents are
localized, because they can produce a jump at the edge of S. -/
theorem copies_div {v : W} (hv : v ∈ Gᗮ) (hm : mean v = 0) :
    Tendsto (fun n => G.starProjection (copies hS (t n) n v)) atTop (𝓝 0) := by
  have hb := P3.balanced_dense hv
  rw [P3.balanced, Submodule.map_span] at hb
  have he : (G.starProjection.comp (avgBlock S)) v = 0 := by
    rw [ContinuousLinearMap.comp_apply, avgBlock_apply, hm]
    have h0 : block S 0 = 0 := by
      apply PiLp.ext
      intro i
      exact zero_smul ℂ (mask S)
    rw [h0,map_zero]
  rw [← he]
  refine pass_to_closure hS t _ G.norm_starProjection_apply_le _ ?_ v hb
  rintro _ ⟨u, ⟨k,a,ha,rfl⟩, rfl⟩
  exact balanced_wave hS t k a ha

end Milton.P4
