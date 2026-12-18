import Milton.P8.Inserts
import Milton.P8.Packing
import Milton.P8.Holes
import Milton.P8.CubicalFacts

/-! Trimming the extreme phase to closed, strictly separated cubes. This
preserves the support of every dual test. The volume decrease can be made
small after the finitely many smooth primal tests have been fixed. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

variable {d n m : ℕ} {p : Phase} {U W : Set (X d)} {D A : Tensor d} {f ε δ : ℝ}

theorem cubical_approx (hd : dimOK d) (hu : U ⊆ openCube d)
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
  obtain ⟨m,q,hq,hdis,hcov⟩ := pack_open hd _ _ isOpen_interior hi hδ
  rw [periodMeasureReal_apply_of_subset hi, openPeriod_standard, measureReal_congr hae,
    measureReal_def volume (openCube d), volume_openCube, ENNReal.toReal_one, div_one] at hcov
  obtain ⟨q',hs,_,ht⟩ := shrink_to_total hd q hdis hp hcov
  have hW : (⋃ i, closedPatch (q' i)) ⊆ U :=
    iUnion_subset (fun i => (hs i).trans ((hq i).trans interior_subset))
  have hd' : Pairwise fun i j => Disjoint (closedPatch (q' i)) (closedPatch (q' j)) :=
    fun i j hij => (hdis hij).mono (hs i) (hs j)
  have hc : Cubical (⋃ i, closedPatch (q' i)) := ⟨_,q',rfl,hd'⟩
  refine ⟨_,hW,hc,?_⟩
  have hfin : volume U ≠ ⊤ := measure_ne_top_of_subset hu (by simp [volume_openCube])
  rw [measureReal_sdiff hW hc.isCompact.measurableSet hfin, volume_closedUnion q' hd', ht]
  exact le_of_eq (sub_sub_cancel _ _)

theorem localTest.continuous {z : Field d} {F : V d} (hz : localTest p F z) :
    Continuous z := by
  cases p with
  | void =>
    obtain ⟨w,hw,_,he⟩ := hz.2
    rw [funext he]
    have hG : Continuous (fun x i j => fderiv ℝ w x (Pi.single j 1) i) := by
      refine continuous_pi (fun i => continuous_pi fun j => ?_)
      exact (continuous_apply i).comp
        ((hw.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Pi.single j 1)))
    exact continuous_const.add ((symMap d).continuous.comp hG)
  | rigid =>
    obtain ⟨τ,hτ,_,he⟩ := hz.2
    rw [funext he.2]
    exact continuous_const.add hτ.continuous

theorem localTest.continuous_quad {z : Field d} {F : V d} (hz : localTest p F z)
    (D : Tensor d) : Continuous (fun x => quad D (z x)) :=
  hz.continuous.inner (D.continuous.comp hz.continuous)

theorem cubeCost_trim {z : Field d} {F : V d} (hz : localTest p F z)
    (hu : U ⊆ openCube d) (hm : NullMeasurableSet U volume)
    (hw : W ⊆ U) (hc : Cubical W) (D : Tensor d) :
    cubeCost W D z = cubeCost U D z + ∫ x in U \ W, quad D (z x) := by
  have hi : IntegrableOn (fun x => quad D (z x)) (openCube d) volume :=
    ((hz.continuous_quad D).continuousOn.integrableOn_compact
      (isCompact_closedCube d)).mono_set (openCube_subset d)
  rw [cubeCost, cubeCost, setIntegral_sdiff hc.isCompact.measurableSet hi (hw.trans hu),
    setIntegral_sdiff₀ hm hi hu,
    setIntegral_sdiff hc.isCompact.measurableSet (hi.mono_set hu) hw]
  ring

theorem cubeCost_trim_le {z : Field d} {F : V d} (hz : localTest p F z)
    (hu : U ⊆ openCube d) (hm : NullMeasurableSet U volume)
    (hw : W ⊆ U) (hc : Cubical W) (D : Tensor d) {C : ℝ}
    (hb : ∀ x ∈ closedCube d, ‖quad D (z x)‖ ≤ C) :
    cubeCost W D z ≤ cubeCost U D z + volume.real (U \ W) * |C| := by
  have hs : U \ W ⊆ closedCube d := sdiff_subset.trans (hu.trans (openCube_subset d))
  have hi : IntegrableOn (fun x => quad D (z x)) (U \ W) volume :=
    ((hz.continuous_quad D).continuousOn.integrableOn_compact
      (isCompact_closedCube d)).mono_set hs
  have hfin : volume (U \ W) ≠ ⊤ := measure_ne_top_of_subset hs (isCompact_closedCube d).measure_lt_top.ne
  rw [cubeCost_trim hz hu hm hw hc]
  apply add_le_add_right
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae hi (integrableOn_const hfin)
  filter_upwards [ae_restrict_mem₀ (hm.diff hc.isCompact.measurableSet.nullMeasurableSet)] with x hx
  have hb' := hb x (hs hx)
  rw [Real.norm_eq_abs] at hb'
  exact (le_abs_self _).trans (hb'.trans (le_abs_self _))

theorem cubeCost_trim_dual {z : Field d} {F : V d} (hz : localTest p F z)
    (hu : U ⊆ openCube d) (hm : NullMeasurableSet U volume)
    (hw : W ⊆ U) (hc : Cubical W) (D : Tensor d)
    (hs : ∀ᵐ x ∂volume, x ∈ U → z x = 0) :
    cubeCost W D z = cubeCost U D z := by
  rw [cubeCost_trim hz hu hm hw hc, add_eq_left]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hs,
    ae_restrict_mem₀ (hm.diff hc.isCompact.measurableSet.nullMeasurableSet)] with x h hx
  rw [h hx.1, quad_at_zero]
  rfl

theorem Insert.trim {F : Fin n → V d} {H : Fin m → V d}
    {P : Fin n → ℝ} {Q : Fin m → ℝ}
    (h : Insert p D f F H P Q (ε/2) U) (hd : dimOK d) (hε : 0 < ε) :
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
  obtain ⟨W,hw,hc,hvol⟩ := cubical_approx hd h.inside h.regular hδ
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
theorem joint_insert_cubical (hloc : LocalTests) (hd : dimOK d)
    (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (hchar : ∀ c : Cell d, dualCharacterization c p)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Cubical U ∧ Insert p D f F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  obtain ⟨_,hi⟩ := joint_insert hloc hd hD ha hA hchar F H (half_pos hε)
  exact hi.trim hd hε

end Milton.P8
