import Milton.P8.CubicalFacts
import Milton.P8.Periodize
import Milton.P8.Packing

/-! Periodizing a compact subset of the open period adds no boundary
in the closed period. In particular no extra face of the period must
be counted when estimating interface measure. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
variable {d : ℕ} {L : Lattice d} {K : Set (X d)}

private theorem eventually_off_compact (hc : IsCompact K) (hk : K ⊆ openPeriod L)
    {x : X d} (hx : wrap L x ∉ openPeriod L) : ∀ᶠ y in 𝓝 x, wrap L y ∉ K := by
  rcases K.eq_empty_or_nonempty with h | hn
  · simp [h]
  obtain ⟨i,hi⟩ := wrap_boundary_index hx
  let f (z : X d) := L.symm z i
  have hf : Continuous f := (continuous_apply i).comp L.symm.continuous
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hlo : 0 < f a := (mem_openCube.mp (mem_openPeriod.mp (hk ha)) i).1
  have hhi : f b < 1 := (mem_openCube.mp (mem_openPeriod.mp (hk hb)) i).2
  have hδ : 0 < min (f a) (1 - f b) := lt_min hlo (sub_pos.mpr hhi)
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto x) _ hδ] with y hxy
  rw [Real.dist_eq, abs_lt, lt_min_iff] at hxy
  intro hy
  have hl : f a ≤ f (wrap L y) := hmin hy
  have hu : f (wrap L y) ≤ f b := hmax hy
  have hfy : f (wrap L y) = f y - (⌊f y⌋ : ℝ) := by
    simp only [f, wrap, L.symm_apply_apply]
    rfl
  rw [hfy] at hl hu
  change f x = (⌊f x⌋ : ℝ) at hi
  rcases le_or_gt ⌊f x⌋ ⌊f y⌋ with h | h
  · have h' : (⌊f x⌋ : ℝ) ≤ ⌊f y⌋ := by exact_mod_cast h
    linarith only [hl,h',hi,hxy.2.1]
  · have h' : (⌊f y⌋ : ℝ) + 1 ≤ ⌊f x⌋ := by exact_mod_cast Int.add_one_le_iff.mpr h
    have hs : -(1 - f b) ≤ -min (f a) (1 - f b) := neg_le_neg (min_le_right _ _)
    linarith only [hu,h',hi,hs,hxy.1]

theorem isClosed_wrap (hc : IsCompact K) (hk : K ⊆ openPeriod L) :
    IsClosed (wrap L ⁻¹' K) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases hi : wrap L x ∈ openPeriod L
  · obtain ⟨n,hn⟩ := wrap_translate L x
    let a := L (fun i => (n i : ℝ))
    have hf : Continuous (fun y : X d => y + a) := continuous_id.add continuous_const
    have hxa : x + a ∈ openPeriod L \ K := hn.symm ▸ (show wrap L x ∈ openPeriod L \ K from ⟨hi,hx⟩)
    filter_upwards [(hf.tendsto x).eventually
      (((isOpen_openPeriod L).sdiff hc.isClosed).mem_nhds hxa)] with y hy
    have he : wrap L y = y + a := (wrap_add L n y).symm.trans (wrap_eq_self hy.1)
    exact show wrap L y ∉ K by rw [he]; exact hy.2
  · exact eventually_off_compact hc hk hi

theorem isClosed_wrap_patch (q : Patch L) : IsClosed (wrap L ⁻¹' closedPatch q) :=
  isClosed_wrap (isCompact_closedPatch q) (closedPatch_subset q)

theorem wrap_interior_closed_period {x : X d}
    (hx : x ∈ L '' closedCube d) (hi : wrap L x ∈ openPeriod L) :
    x ∈ openPeriod L := by
  rw [mem_openPeriod,wrap,L.symm_apply_apply,mem_openCube] at hi
  obtain ⟨z,hz,rfl⟩ := hx
  rw [mem_openPeriod,L.symm_apply_apply,mem_openCube]
  intro i
  have h := (hi i).1
  rw [L.symm_apply_apply] at h
  have hz₀ : 0 ≤ z i := hz.1 i
  have hz₁ : z i ≤ 1 := hz.2 i
  exact ⟨hz₀.lt_of_ne (fun he => by simp [← he] at h),
    hz₁.lt_of_ne (fun he => by simp [he] at h)⟩

theorem frontier_wrap_subset (hc : IsCompact K) (hk : K ⊆ openPeriod L) :
    frontier (wrap L ⁻¹' K) ∩ (L '' closedCube d) ⊆ frontier K := by
  intro x hx
  have h : wrap L x ∈ K := (isClosed_wrap hc hk).frontier_subset hx.1
  have hp := wrap_interior_closed_period hx.2 (hk h)
  rw [wrap_eq_self hp] at h
  refine ⟨subset_closure h,fun hi => hx.1.2 (interior_mono ?_ hi)⟩
  intro y hy
  rw [mem_preimage,wrap_eq_self (hk hy)]
  exact hy

theorem frontier_wrap_null (hc : IsCompact K) (hk : K ⊆ openPeriod L)
    (h : volume (frontier K) = 0) : periodMeasure L (frontier (wrap L ⁻¹' K)) = 0 := by
  rw [periodMeasure_apply]
  have hs : frontier (wrap L ⁻¹' K) ∩ openPeriod L ⊆ frontier K :=
    (inter_subset_inter Subset.rfl (image_mono (openCube_subset d))).trans (frontier_wrap_subset hc hk)
  simp [measure_mono_null hs h]

theorem frontier_wrap_patch_null (q : Patch L) :
    periodMeasure L (frontier (wrap L ⁻¹' closedPatch q)) = 0 := by
  apply frontier_wrap_null (isCompact_closedPatch q) (closedPatch_subset q)
  apply measure_mono_null _ (volume_closedPatch_sdiff q)
  intro x hx
  exact ⟨(isCompact_closedPatch q).isClosed.frontier_subset hx,
    fun hy => hx.2 (interior_maximal (region_subset_closedPatch q) q.isOpen_region hy)⟩

end Milton.P8
