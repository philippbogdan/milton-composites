import Milton.P8.RimAverage
import Milton.P8.RimBound
import Milton.P8.RimOpening

/-! Simultaneous insertion on the physical cube. The bound B is supplied
before selecting the inner core, and only after that choice is the
physical scale r sent to zero. All loads share the same core, scale
and retained open set. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace Rim

variable {d : ℕ} {c : Cell d} {p : Phase} {D : Tensor d}
  {F : V d} {z u : Field d} {W U O K : Set (X d)} {ε δ r : ℝ}

theorem inner_cost_le (hD : pd D) (hw : IsOpen W) (ho : IsOpen O)
    (hok : O ⊆ K) (hk : K ⊆ openCube d) {v : Field d}
    (hu : Continuous u) (he : ∀ x ∈ K, v x = u (r⁻¹ • x)) :
    (∫ x in O \ copySet W r, quad D (v x)) ≤
      cubeCost (copySet W r) D (fun x => u (r⁻¹ • x)) := by
  let g := fun x : X d => u (r⁻¹ • x)
  have hg : Continuous g := hu.comp (continuous_id.const_smul r⁻¹)
  have hq : Continuous (fun x => quad D (g x)) := hg.inner (D.continuous.comp hg)
  calc
    _ = ∫ x in O \ copySet W r, quad D (g x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (ho.measurableSet.diff (copyOpen hw r).measurableSet)]
        with x hx
      rw [he x (hok hx.1)]
    _ ≤ _ := setIntegral_mono_set (integrable_on_cube hq sdiff_subset)
      (Eventually.of_forall fun x => (pd_psd hD).2 _)
      (Eventually.of_forall fun x hx => ⟨hk (hok hx.1),hx.2⟩)

theorem copy_estimate (hD : pd D) (hw : IsOpen W) (hp : periodic c.lattice (fun x => x ∈ W))
    (hu : Prepared c p D F z W ε u) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ K : Set (X d), IsCompact K → K ⊆ openCube d →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ v, localTest p F v ∧
        (∀ x ∈ K, v x = u (r⁻¹ • x)) ∧
        ∀ O U : Set (X d), IsOpen O → IsOpen U → O ⊆ K → U ⊆ O ∩ copySet W r →
          volume.real (openCube d \ U) - volume.real (O \ copySet W r) ≤ 2*δ →
            cubeCost U D v ≤ energy c D z + 3*ε := by
  obtain ⟨B,_,_,hcopy⟩ := hu.copies
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖D‖ * B^2 * (2*δ) < ε := by
    have ht : Tendsto (fun δ : ℝ => ‖D‖ * B^2 * (2*δ)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((hid.const_mul 2).const_mul (‖D‖ * B^2))
    exact ht.eventually_lt_const hε
  filter_upwards [hsmall] with δ hδ
  intro K hK hk
  filter_upwards [hcopy K hK hk,
    (copy_cost hw hp hu).eventually_lt_const (lt_add_of_pos_right _ hε)] with r hr hcost
  obtain ⟨v,hv,hv',he,hb⟩ := hr
  refine ⟨v,hv,he,?_⟩
  intro O U ho hopen hok hsub hdiff
  have hst : O \ copySet W r ⊆ openCube d \ U :=
    fun _ hx => ⟨hk (hok hx.1),fun hy => hx.2 (hsub hy).2⟩
  have hq : Continuous (fun x => quad D (v x)) := hv'.inner (D.continuous.comp hv')
  have ht := enlarge_cost hst ((isOpen_openCube d).measurableSet.diff hopen.measurableSet)
    (cube_finite sdiff_subset) (integrable_on_cube hq sdiff_subset)
    (fun x hx => qBound_of_norm D (hb x hx.1))
  have hc := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ ‖D‖ * B^2 by positivity)
  have hinner := inner_cost_le hD hw ho hok hk hu.continuous he
  unfold cubeCost at hcost hinner ⊢
  linarith only [ht,hc,hδ,hinner,hcost,hu.cost]

end Rim

open Rim

/-- The final cube argument only uses the dimensional restriction
in the smooth preparation, and works in all dimensions at least two. -/
theorem localTests_all_of_smooth (hsmooth : SmoothTests) :
  ∀ d : ℕ, 2 ≤ d → ∀ (p : Phase) (D : Tensor d), pd D →
  ∀ c : Cell d, c.avg (frontier c.solid) = 0 →
  ∀ (n m : ℕ) (F : Fin n → V d) (z : Fin n → Field d)
    (H : Fin m → V d) (y : Fin m → Field d),
    (∀ i, primal c p (F i) (z i)) → (∀ j, dual c p (H j) (y j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ U : Set (X d), U ⊆ openCube d ∧ NullMeasurableSet U volume ∧
      volume (frontier U) = 0 ∧ |cubeFrac U - c.frac| ≤ ε ∧
      (∀ i, ∃ z' : Field d, localTest p (F i) z' ∧
        cubeCost U D z' ≤ energy c D (z i) + ε) ∧
      ∀ j, ∃ y' : Field d, localTest p.other (H j) y' ∧
        (∀ᵐ x ∂volume, x ∈ U → y' x = 0) ∧
        cubeCost U D.inverse y' ≤ energy c D.inverse (y j) + ε := by
  intro d hd p D hD c hreg n m F z H y hz hy ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨W,hw,hp,hfrac,hz',hy'⟩ :=
    hsmooth d hd p D hD c hreg n m F z H y hz hy (ε/3) he
  choose u hu using hz'
  choose v hv hzero using hy'
  have ha := eventually_all.mpr (fun i => copy_estimate hD hw hp (hu i) he)
  have hb := eventually_all.mpr (fun j => copy_estimate (inverse_pd hD) hw hp (hv j) he)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (ε/6) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨δ,⟨hδ,hδ'⟩,hpr,hdu⟩ := (hsmall.and (ha.and hb)).exists
  obtain ⟨O,K,ho,hK,hok,hk,_,hcore⟩ := openApprox (isOpen_openCube d) Subset.rfl hδ
  have hpa := eventually_all.mpr (fun i => hpr i K hK hk)
  have hda := eventually_all.mpr (fun j => hdu j K hK hk)
  have hav := Metric.tendsto_nhds.mp (copy_fraction hw hp) (ε/3) he
  obtain ⟨r,hr,hpri,hdua⟩ := (hav.and (hpa.and hda)).exists
  have hoq := hok.trans hk
  obtain ⟨U,_,hU,_,hsub,hsub',hfront,hvol⟩ := openApprox (ho.inter (copyOpen hw r))
    (inter_subset_left.trans hoq) hδ
  have huow := hsub.trans hsub'
  obtain ⟨hdiff,hf⟩ := rim_difference ho (copyOpen hw r) hU hoq huow hcore hvol
  refine ⟨U,(huow.trans inter_subset_left).trans hoq,hU.measurableSet.nullMeasurableSet,
    hfront,?_,?_,?_⟩
  · change dist (cubeFrac (copySet W r)) (c.avg.real Wᶜ) < ε/3 at hr
    rw [Real.dist_eq] at hr
    have h1 := abs_sub_le (cubeFrac U) (cubeFrac (copySet W r)) c.frac
    have h2 := abs_sub_le (cubeFrac (copySet W r)) (c.avg.real Wᶜ) c.frac
    linarith only [h1,h2,hr,hfrac,hf,hδ']
  · intro i
    obtain ⟨u',ht,_,hcost⟩ := hpri i
    refine ⟨u',ht,?_⟩
    linarith only [hcost O U ho hU hok huow hdiff]
  · intro j
    obtain ⟨v',ht,hval,hcost⟩ := hdua j
    refine ⟨v',ht,Eventually.of_forall (fun x hx => ?_),?_⟩
    · rw [hval x (hok (huow hx).1)]
      exact hzero j _ (huow hx).2
    · linarith only [hcost O U ho hU hok huow hdiff]

theorem localTests_of_smooth (hsmooth : SmoothTests) : LocalTests := by
  intro d hd
  exact localTests_all_of_smooth hsmooth d (by unfold dimOK at hd; omega)

end Milton.P8
