import Milton.P8.RigidTemplate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-!
Local uniqueness, motion transfer across overlaps, and passage along a
translated chain. All equalities extracted from weak displacements refer
to motions on open sets or their proved contact values.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped NNReal ContDiff Pointwise

variable {d : ℕ} {L : Lattice d} {s t F : Set (X d)} {u v : X d → X d}
variable {m n : Motion d} {x y q b : X d} {H : V d}

theorem continuous_agree {f g : X d → X d} (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpen s) (ha : ∀ᵐ x ∂volume, x ∈ s → f x = g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_contra hne
  have hp := (ho.inter (isClosed_eq hf hg).isOpen_compl).measure_pos volume
    (show (s ∩ {y | f y = g y}ᶜ).Nonempty from ⟨x,hx,hne⟩)
  apply hp.ne'
  rw [ae_iff] at ha
  refine measure_mono_null ?_ ha
  intro y hy hy'
  exact hy.2 (hy' hy.1)

theorem Matches.unique (hm : Matches L u s m) (hn : Matches L u t n)
    (hx : x ∈ interior s) (hy : x ∈ interior t) : m = n := by
  let U := interior s ∩ interior t
  have ho : IsOpen U := isOpen_interior.inter isOpen_interior
  have hi : (interior (closure U)).Nonempty :=
    ⟨x,ho.subset_interior_iff.mpr subset_closure ⟨hx,hy⟩⟩
  have he : ∀ z ∈ U, m (L z) = n (L z) := by
    apply continuous_agree (m.continuous.comp L.continuous) (n.continuous.comp L.continuous) ho
    filter_upwards [hm,hn] with z h₁ h₂ hz using (h₁ hz.1).symm.trans (h₂ hz.2)
  exact Motion.eq_of_agree (L := L) (p := 0) hi (by simpa using he)

theorem Matches.near (hm : Matches L u s m) (hx : x ∈ interior s) :
    Near L u x (m.rebase (L x)) := by
  refine ⟨interior s,isOpen_interior,hx,?_⟩
  filter_upwards [hm] with y hy h
  rw [hy h]
  change m (L y) = m.rebase (L x) (L (y-x))
  rw [Motion.rebase_eval,map_sub,add_sub_cancel]

theorem Near.unique (hm : Near L u x m) (hn : Near L u x n) : m = n := by
  obtain ⟨U,hU,hx,he⟩ := hm
  obtain ⟨V,hV,hy,hf⟩ := hn
  have ho := hU.inter hV
  have hi : (interior (closure (U ∩ V))).Nonempty :=
    ⟨x,ho.subset_interior_iff.mpr subset_closure ⟨hx,hy⟩⟩
  apply Motion.eq_of_agree (L := L) (p := x) hi
  refine continuous_agree (m.continuous.comp (L.continuous.comp
      (continuous_id.sub continuous_const))) (n.continuous.comp (L.continuous.comp
      (continuous_id.sub continuous_const))) ho ?_
  filter_upwards [he,hf] with z h₁ h₂ hz using (h₁ hz.1).symm.trans (h₂ hz.2)

theorem Near.translate {a : X d} (h : Near L (fun z => u (z+a)) x m) :
    Near L u (x+a) m := by
  obtain ⟨U,hU,hx,he⟩ := h
  refine ⟨(fun z => z + -a) ⁻¹' U,hU.preimage (continuous_id.add continuous_const),
    by simpa using hx,?_⟩
  filter_upwards [(measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae he]
    with y hy h
  have hy' := hy h
  simpa only [neg_add_cancel_right,add_neg_cancel_right,← sub_eq_add_neg,sub_add_eq_sub_sub,
    sub_right_comm,sub_add_cancel] using hy'

theorem Near.repeat {a : X d} (h : Near L u x m) {v : X d}
    (hp : ∀ z, u (z+a) = u z + v) : Near L u (x+a) ⟨m.base+v,m.rot,m.skew⟩ := by
  apply Near.translate (a := a)
  obtain ⟨U,hU,hx,he⟩ := h
  refine ⟨U,hU,hx,?_⟩
  filter_upwards [he] with y hy h
  rw [hp,hy h]
  abel

theorem Coherent.mono (hu : Coherent L F u) (h : s ⊆ F) : Coherent L s u :=
  ⟨fun A ha hs => hu.rigid A ha (hs.trans h),
    fun A B ha hb hs ht => hu.contact A B ha hb (hs.trans h) (ht.trans h)⟩

def place (J : Lattice d) (a : X d) := J.toHomeomorph.trans (Homeomorph.addRight a)

theorem place_apply (J : Lattice d) (a x : X d) : place J a x = J x + a := rfl

theorem place_ae (J : Lattice d) (a : X d) {p : X d → Prop}
    (h : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂volume, p (place J a x) := by
  have he := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h
  rw [ae_iff] at he ⊢
  have heq : {x | ¬p (place J a x)} = J.symm '' {y | ¬p (y+a)} := by
    ext x
    exact ⟨fun hx => ⟨J x,hx,J.symm_apply_apply _⟩,by
      rintro ⟨y,hy,rfl⟩
      simpa only [mem_ofPred_eq,place_apply,J.apply_symm_apply] using hy⟩
  rw [heq,Measure.addHaar_image_continuousLinearEquiv,he,mul_zero]

theorem Body.place (hs : Body s) (J : Lattice d) (a : X d) :
    Body (Rigid.place J a '' s) := by
  refine ⟨hs.compact.image (Rigid.place J a).continuous,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t r ht hr htr
    refine ⟨t • x+r • y,hs.convex hx hy ht hr htr,?_⟩
    simp only [place_apply,map_add,map_smul,smul_add]
    conv_lhs => rhs; rw [← one_smul ℝ a,← htr,add_smul]
    abel
  · rw [← (Rigid.place J a).image_interior]
    exact hs.thick.image _

def Motion.pull (m : Motion d) (L : Lattice d) (a : X d) (γ : ℝ) : Motion d :=
  ⟨γ • m (L a), m.rot, m.skew⟩

theorem Motion.pull_eval (m : Motion d) {K J : Lattice d} {γ : ℝ}
    (hK : ∀ x, K x = γ • L (J x)) (a x : X d) :
    m.pull L a γ (K x) = γ • m (L (place J a x)) := by
  change γ • m (L a) + m.rot (K x) = _
  rw [place_apply,add_comm (J x),map_add,m.inc,hK,map_smul]
  exact (smul_add _ _ _).symm

theorem Matches.pull (hm : Matches L u s m) {K J : Lattice d} {γ : ℝ}
    (hK : ∀ x, K x = γ • L (J x)) (a : X d) :
    Matches K (fun x => γ • u (place J a x)) (place J a ⁻¹' s) (m.pull L a γ) := by
  unfold Matches
  rw [← (place J a).preimage_interior]
  filter_upwards [place_ae J a hm] with x hx hs
  rw [hx hs]
  exact (m.pull_eval hK a x).symm

theorem Coherent.pull (h : Coherent L F u) {K J : Lattice d} {γ : ℝ}
    (hK : ∀ x, K x = γ • L (J x)) (a : X d) (hs : s ⊆ place J a ⁻¹' F) :
    Coherent K s (fun x => γ • u (place J a x)) := by
  let e := place J a
  have hb (B) (hB : Body B) (hB' : B ⊆ s) : ∃ m,
      Matches L u (e '' B) m ∧ Matches K (fun x => γ • u (e x)) B (m.pull L a γ) := by
    obtain ⟨m,hm⟩ := h.rigid _ (hB.place J a) (image_subset_iff.mpr (hB'.trans hs))
    refine ⟨m,hm,?_⟩
    simpa only [e,preimage_image_eq _ (place J a).injective] using hm.pull hK a
  constructor
  · intro B hB hB'
    obtain ⟨m,_,hm⟩ := hb B hB hB'
    exact ⟨_,hm⟩
  · intro B C hB hC hB' hC' m n hm hn x hx hx'
    obtain ⟨m',hu,hv⟩ := hb B hB hB'
    obtain ⟨n',hw,hz⟩ := hb C hC hC'
    obtain ⟨b,hb⟩ := hB.thick
    obtain ⟨c,hc⟩ := hC.thick
    rw [hm.unique hv hb hb,hn.unique hz hc hc,Motion.pull_eval _ hK,Motion.pull_eval _ hK]
    apply congrArg (γ • ·)
    apply h.contact _ _ (hB.place J a) (hC.place J a)
      (image_subset_iff.mpr (hB'.trans hs)) (image_subset_iff.mpr (hC'.trans hs)) _ _ hu hw _
      ⟨mem_image_of_mem _ hx.1,mem_image_of_mem _ hx.2⟩
    exact hx'.imp_right (by
      rintro ⟨y,hy,hne⟩
      exact ⟨e y,⟨mem_image_of_mem _ hy.1,mem_image_of_mem _ hy.2⟩,e.injective.ne hne⟩)

theorem ExactRigid.pull (h : ExactRigid L F u) {K J : Lattice d} {γ : ℝ}
    (hK : ∀ x, K x = γ • L (J x)) (a : X d) :
    ExactRigid K (place J a ⁻¹' F) (fun x => γ • u (place J a x)) := by
  filter_upwards [place_ae J a h] with x hx hf
  obtain ⟨m,hm⟩ := hx hf
  refine ⟨m.pull L a γ,?_⟩
  filter_upwards [((place J a).continuous.continuousAt (x := x)).eventually hm]
    with y hy
  exact ⟨hy.1,by rw [hy.2]; exact (m.pull_eval hK a y).symm⟩

theorem Body.regular (hs : Body s) : volume (frontier s) = 0 := by
  obtain ⟨x,hx⟩ := hs.thick
  have hi : volume (interior s) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt hs.compact.measure_lt_top).ne
  have hbound (a : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
      a ^ Module.finrank ℝ (X d) * volume.real s ≤ volume.real (interior s) := by
    have hsub : ((1-a) • x) +ᵥ (a • s) ⊆ interior s := by
      rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hs.convex.combo_interior_self_mem_interior hx hy (sub_pos.mpr hb) ha
        (sub_add_cancel _ _)
    have h := measureReal_mono hsub hi
    rw [measureReal_def,measure_vadd,Measure.addHaar_smul_of_nonneg _ ha,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha _)] at h
    exact h
  have hle : volume.real s ≤ volume.real (interior s) := by
    have ht : Tendsto (fun a : ℝ => a ^ Module.finrank ℝ (X d) * volume.real s)
        (𝓝[<] 1) (𝓝 (volume.real s)) := by
      have hc : Continuous (fun a : ℝ => a ^ Module.finrank ℝ (X d) * volume.real s) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 1) (s := Iio 1)
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (le_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with a ha hb using hbound a hb ha
  rw [frontier,hs.compact.isClosed.closure_eq,
    measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet hi,
    tsub_eq_zero_iff_le]
  exact (ENNReal.toReal_le_toReal hs.compact.measure_lt_top.ne hi).mp hle

theorem Body.exact (hs : Body s) (m : Motion d) (he : ∀ x ∈ s, u x = m (L x)) :
    ExactRigid L s u := by
  have ha : ∀ᵐ x ∂volume, x ∉ frontier s := ae_iff.mpr (by simpa using hs.regular)
  filter_upwards [ha] with x hx h
  have hi : x ∈ interior s := by_contra fun h' => hx ⟨subset_closure h,h'⟩
  refine ⟨m,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy using ⟨hy,he y hy⟩

theorem ExactRigid.congr (hu : ExactRigid L s u) (he : EqOn u v s) :
    ExactRigid L s v := by
  filter_upwards [hu] with x hx hs
  obtain ⟨m,hm⟩ := hx hs
  refine ⟨m,?_⟩
  filter_upwards [hm] with y hy using ⟨hy.1,(he hy.1).symm.trans hy.2⟩

theorem exactRigid_iUnion {ι : Type*} [Countable ι] {f : ι → Set (X d)}
    (h : ∀ i, ExactRigid L (f i) u) : ExactRigid L (⋃ i, f i) u := by
  filter_upwards [ae_all_iff.mpr h] with x hx hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  obtain ⟨m,hm⟩ := hx i hi
  refine ⟨m,?_⟩
  filter_upwards [hm] with y hy using ⟨mem_iUnion.mpr ⟨i,hy.1⟩,hy.2⟩

theorem regular_iUnion_of_closed {ι : Type*} [Countable ι] {f : ι → Set (X d)}
    (hc : IsClosed (⋃ i, f i)) (h : ∀ i, volume (frontier (f i)) = 0) :
    volume (frontier (⋃ i, f i)) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null h)
  rw [frontier,hc.closure_eq]
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  exact mem_iUnion.mpr ⟨i,subset_closure hi,fun h' => hx.2 (interior_mono (subset_iUnion f i) h')⟩

end Milton.P8.Rigid
