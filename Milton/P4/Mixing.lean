import Milton.P4.Tiling

/-!
Repetition followed by restriction preserves the mean asymptotically,
uniformly with respect to the choice of translations. The real-valued
test may be any integrable function.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set UnitAddTorus
open scoped Topology Classical Milton.P6 InnerProductSpace

variable {S : Set T} (hS : MeasurableSet S) (t : ℕ → T)

private theorem mean_from_normal (i : Fin 3) (k : Fin 3 → ℤ) (w : H) :
    ⟪axis i (mode 0), polarTest k w⟫_ℂ = (k i : ℂ) * ⟪mode 0, w⟫_ℂ := by
  change ⟪axis i (mode 0), Gᗮ.starProjection (polar k w)⟫_ℂ = _
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (axis_mode_zero_mem i),
    ← inner_conj_symm, inner_axis, inner_conj_symm, polar_apply, inner_smul_right]

private theorem tile_mean_mode (k : Fin 3 → ℤ) :
    Tendsto (fun n => ⟪mode 0, tile hS (t n) n (mode k)⟫_ℂ -
      (volume.real S:ℂ) * ⟪mode 0, mode k⟫_ℂ) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst k
    simp [tile_zero,mask_inner hS, inner_self_eq_norm_sq_to_K, mode_norm]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have hc : (k i:ℂ) ≠ 0 := by exact_mod_cast hi
  have h := (tendsto_const_nhds (x := axis i (mode 0))).inner (𝕜 := ℂ)
    (tile_test hS t polarTest polarTest_mode k)
  simpa only [mean_from_normal, inv_mul_cancel_left₀ hc, mode_inner (Ne.symm hk),
    mul_zero, sub_zero, inner_zero_right] using h.const_mul (k i:ℂ)⁻¹

theorem tile_mean (u : H) :
    Tendsto (fun n => ⟪mode 0, tile hS (t n) n u⟫_ℂ) atTop
      (𝓝 ((volume.real S:ℂ) * ⟪mode 0,u⟫_ℂ)) := by
  let b := innerSL ℂ (mode 0)
  let L := fun n => b.comp (tile hS (t n) n) - (volume.real S:ℂ) • b
  have hl : ∀ n, ‖L n‖ ≤ ‖b‖ + ‖(volume.real S:ℂ) • b‖ := by
    intro n
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (b.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact tile_le hS (t n) n v
  have h := tendsto_zero_of_span L mode (span_mFourierLp_closure_eq_top (by norm_num))
    _ hl (tile_mean_mode hS t) u
  simpa only [L,b,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply,sub_add_cancel,zero_add] using
      h.add_const ((volume.real S:ℂ) * ⟪mode 0,u⟫_ℂ)

theorem copies_mean (v : W) (i : Fin 3) :
    Tendsto (fun n => mean (copies hS (t n) n v) i) atTop
      (𝓝 ((volume.real S:ℂ) * mean v i)) := by
  have he (u : W) : mean u i = ⟪mode 0,u i⟫_ℂ := by
    rw [mean_inner, ← inner_conj_symm, inner_axis, inner_conj_symm]
  simp only [he]
  exact tile_mean hS t (v i)

include hS in
private theorem volume_copies {B : Set T} (hB : MeasurableSet B) :
    Tendsto (fun n => volume.real (S ∩ (fun x : T => (n+1) • x + t n) ⁻¹' B))
      atTop (𝓝 (volume.real S * volume.real B)) := by
  have he (n : ℕ) :
      tile hS (t n) n (mask B) = mask (S ∩ (fun x : T => (n+1) • x + t n) ⁻¹' B) := by
    apply Lp.ext
    filter_upwards [tile_ae hS (t n) n (mask B),
      (dilate_preserving (t n) n).quasiMeasurePreserving.ae (indicator2_ae hB),
      indicator2_ae (hS.inter (hB.preimage (dilate_preserving (t n) n).measurable))]
      with x hx hm hi
    simp only [hx,mask,hm,hi,mem_inter_iff,mem_preimage]
    by_cases ha : x ∈ S <;> simp [ha]
  have h := tile_mean hS t (mask B)
  simp only [he, mask_inner (hS.inter (hB.preimage (dilate_preserving _ _).measurable)),
    mask_inner hB, ← Complex.ofReal_mul] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h

private theorem restricted_lip (S : Set T) {f : T → T} (hf : MeasurePreserving f volume volume) :
    LipschitzWith 1 (fun u : Lp ℝ 1 (volume : Measure T) => ∫ x in S, u (f x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have hg (u : Lp ℝ 1 (volume : Measure T)) :
      Integrable (fun x => u (f x)) volume :=
    hf.integrable_comp_of_integrable (L1.integrable_coeFn u)
  have hs : (∫ x in S, (u-v) (f x)) = (∫ x in S, u (f x)) - ∫ x in S, v (f x) := by
    rw [← integral_sub (hg u).integrableOn (hg v).integrableOn]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hf.quasiMeasurePreserving.ae (Lp.coeFn_sub u v)] with x hx
    exact hx
  rw [← hs, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (hg (u-v)).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_)
  have he := integral_map hf.measurable.aemeasurable
    (f := fun x => ‖(u-v) x‖) (by rw [hf.map_eq]; exact (L1.integrable_coeFn _).norm.aestronglyMeasurable)
  rw [hf.map_eq] at he
  exact he.symm

include hS in
theorem copies_integral (f : T → ℝ) (hf : Integrable f volume) :
    Tendsto (fun n => ∫ x in S, f ((n+1) • x + t n)) atTop
      (𝓝 (volume.real S * ∫ x, f x)) := by
  let a n := fun x : T => (n+1) • x + t n
  have hm n : MeasurePreserving (a n) volume volume := dilate_preserving _ _
  refine Integrable.induction (fun g => Tendsto (fun n => ∫ x in S, g (a n x))
    atTop (𝓝 (volume.real S * ∫ x, g x))) ?_ ?_ ?_ ?_ hf
  · intro c B hB _
    have he (n : ℕ) :
        (∫ x in S, B.indicator (fun _ => c) (a n x)) = volume.real (S ∩ (a n ⁻¹' B)) * c := by
      have hi : (fun x => B.indicator (fun _ => c) (a n x)) =
          (a n ⁻¹' B).indicator (fun _ => c) := by
        funext x
        exact (indicator_comp_right (s := B) (g := fun _ => c) (a n)).symm
      rw [hi, setIntegral_indicator (hB.preimage (hm n).measurable),
        setIntegral_const, smul_eq_mul]
    simp only [he, integral_indicator_const _ hB, smul_eq_mul]
    rw [← mul_assoc]
    exact (volume_copies hS t hB).mul_const c
  · intro u v _ hu hv h₁ h₂
    have hl (n : ℕ) := (hm n).integrable_comp_of_integrable hu
    have hr (n : ℕ) := (hm n).integrable_comp_of_integrable hv
    simp only [Pi.add_apply, integral_add hu hv, mul_add]
    exact (h₁.add h₂).congr fun n => (integral_add (hl n).integrableOn (hr n).integrableOn).symm
  · refine (LipschitzWith.uniformEquicontinuous _ 1
      (fun n => restricted_lip S (hm n))).equicontinuous.isClosed_setOfPred_tendsto ?_
    have hc := (restricted_lip univ (MeasurePreserving.id (volume : Measure T))).continuous
    simp only [id_eq,setIntegral_univ] at hc
    exact continuous_const.mul hc
  · intro u v huv _ hu
    rw [← integral_congr_ae huv]
    exact hu.congr fun n =>
      integral_congr_ae (ae_restrict_of_ae ((hm n).quasiMeasurePreserving.ae huv))

end Milton.P4
