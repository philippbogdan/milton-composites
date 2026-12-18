import Milton.P8.InsertsAt
import Milton.P8.Trim
import Milton.P8.PackGroups

/-! Compact cubical templates for a fixed dimension, including all
d ≥ 2 of the sharp simultaneous-modulus theorem. The trimmed volume
and energy estimates are those of Trim. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

variable {d n m : ℕ} {p : Phase} {U W : Set (X d)} {D A : Tensor d} {f ε δ : ℝ}

variable {L : Lattice d}

theorem shrink_to_total_at {ι : Type*} [Fintype ι] (hd : 0 < d)
    (q : ι → Patch L) (hq : Pairwise fun i j => Disjoint (q i).region (q j).region)
    {t : ℝ} (ht : 0 < t) (ht' : t < ∑ i, (q i).share) :
    ∃ q' : ι → Patch L, (∀ i, (q' i).place '' closedCube d ⊆ (q i).region) ∧
      Pairwise (fun i j => Disjoint (q' i).region (q' j).region) ∧
      ∑ i, (q' i).share = t := by
  have hd' : d ≠ 0 := hd.ne'
  let s := ∑ i, (q i).share
  have hc : Continuous (fun a : ℝ => a^d*s) := (continuous_id.pow d).mul continuous_const
  have ht0 : t ∈ Icc ((0 : ℝ)^d*s) ((1 : ℝ)^d*s) := by
    simpa [zero_pow hd', s] using (show 0 ≤ t ∧ t ≤ s from ⟨ht.le, ht'.le⟩)
  obtain ⟨a, ha, hval⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht0
  change a^d * s = t at hval
  have hpos : 0 < a := ha.1.lt_of_ne (by
    intro h
    rw [← h, zero_pow hd', zero_mul] at hval
    exact ht.ne hval)
  have hlt : a < 1 := ha.2.lt_of_ne (by
    intro h
    rw [h, one_pow, one_mul] at hval
    exact ht'.ne hval.symm)
  refine ⟨fun i => (q i).shrink a hpos ha.2,
    fun i => (q i).closed_shrink_subset a hpos ha.2 hlt,
    fun _ _ hij => Patch.shrink_disjoint a hpos ha.2 (hq hij), ?_⟩
  simp only [Patch.share_shrink, ← Finset.mul_sum]
  exact hval

theorem cubical_approx_at (hd : 0 < d) (hu : U ⊆ openCube d)
    (hr : volume (frontier U) = 0) (hδ : 0 < δ) :
    ∃ W ⊆ U, Cubical W ∧ volume.real (U \ W) ≤ δ := by
  by_cases hsmall : volume.real U ≤ δ
  · refine ⟨∅,empty_subset _,?_,by simpa using hsmall⟩
    exact ⟨0,Fin.elim0,by simp,fun i => Fin.elim0 i⟩
  have hp : 0 < volume.real U - δ := sub_pos.mpr (not_le.mp hsmall)
  have hae : interior U =ᵐ[volume] U := by
    have ha : ∀ᵐ x ∂volume, x ∉ frontier U := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hr
    filter_upwards [ha] with x hx
    exact ⟨fun hi => interior_subset hi, fun hi =>
      by_contra fun hn => hx ⟨subset_closure hi,hn⟩⟩
  have hi : interior U ⊆ openPeriod (standardLattice d) := by
    rw [openPeriod_standard]
    exact interior_subset.trans hu
  obtain ⟨m,q,hq,hdis,hcov⟩ := pack_open_pos hd _ _ isOpen_interior hi hδ
  rw [periodMeasureReal_apply_of_subset hi, openPeriod_standard, measureReal_congr hae,
    measureReal_def volume (openCube d), volume_openCube, ENNReal.toReal_one, div_one] at hcov
  obtain ⟨q',hs,_,ht⟩ := shrink_to_total_at hd q hdis hp hcov
  have hW : (⋃ i, closedPatch (q' i)) ⊆ U :=
    iUnion_subset (fun i => (hs i).trans ((hq i).trans interior_subset))
  have hd' : Pairwise fun i j => Disjoint (closedPatch (q' i)) (closedPatch (q' j)) :=
    fun i j hij => (hdis hij).mono (hs i) (hs j)
  have hc : Cubical (⋃ i, closedPatch (q' i)) := ⟨_,q',rfl,hd'⟩
  refine ⟨_,hW,hc,?_⟩
  have hfin : volume U ≠ ⊤ := measure_ne_top_of_subset hu (by simp [volume_openCube])
  rw [measureReal_sdiff hW hc.isCompact.measurableSet hfin, volume_closedUnion q' hd', ht]
  exact le_of_eq (sub_sub_cancel _ _)

theorem Insert.trim_at {F : Fin n → V d} {H : Fin m → V d}
    {P : Fin n → ℝ} {Q : Fin m → ℝ}
    (h : Insert p D f F H P Q (ε/2) U) (hd : 0 < d) (hε : 0 < ε) :
    ∃ W, Cubical W ∧ Insert p D f F H P Q ε W := by
  choose z hz he using h.upper
  choose C hC using fun i => (isCompact_closedCube d).exists_bound_of_continuousOn
    ((hz i).continuous_quad D).continuousOn
  have he₂ := half_pos hε
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ i, δ * |C i| < ε/2 := by
    rw [eventually_all]
    intro i
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (tendsto_id.mul_const |C i|).eventually_lt_const (by simpa using he₂)
  obtain ⟨δ,hδ,hδ',hb⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ from
    self_mem_nhdsWithin).and (((eventually_lt_nhds he₂).filter_mono
      nhdsWithin_le_nhds).and hsmall)).exists
  obtain ⟨W,hw,hc,hvol⟩ := cubical_approx_at hd h.inside h.regular hδ
  have hm := hc.isCompact.measurableSet
  refine ⟨W,hc,hc.subset_openCube,hm.nullMeasurableSet,hc.regular,?_,?_,?_⟩
  · have hfin : volume U ≠ ⊤ := measure_ne_top_of_subset h.inside (by simp [volume_openCube])
    have hu := cubeFrac_eq h.inside h.measurable
    have hv := cubeFrac_eq hc.subset_openCube hm.nullMeasurableSet
    have hv' : cubeFrac W - cubeFrac U = volume.real (U \ W) := by
      rw [measureReal_sdiff hw hm hfin]
      linarith only [hu,hv]
    have htri := abs_sub_le (cubeFrac W) (cubeFrac U) f
    rw [hv', abs_of_nonneg measureReal_nonneg] at htri
    linarith only [htri,hvol,hδ',h.fraction]
  · intro i
    refine ⟨z i,hz i,?_⟩
    have hi := cubeCost_trim_le (hz i) h.inside h.measurable hw hc D (hC i)
    have hu := mul_le_mul_of_nonneg_right hvol (abs_nonneg (C i))
    linarith only [hi,hu,hb i,he i]
  · intro j
    obtain ⟨y,hy,hs,hcost⟩ := h.lower j
    refine ⟨y,hy,?_,?_⟩
    · filter_upwards [hs] with x hx using fun hx' => hx (hw hx')
    · rw [cubeCost_trim_dual hy h.inside h.measurable hw hc _ hs]
      linarith only [hcost,hε]

/-- A single finite cubical pattern controls *both* prescribed lists
for any positive definite member of the joint closure. -/
theorem joint_insert_cubical_at (hloc : LocalTestsAt d) (hd : 0 < d)
    (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (hchar : ∀ c : Cell d, dualCharacterization c p)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Cubical U ∧ Insert p D f F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  obtain ⟨_,hi⟩ := joint_insert_at hloc hD ha hA hchar F H (half_pos hε)
  exact hi.trim_at hd hε

end Milton.P8
