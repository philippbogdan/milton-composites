import Milton.P7.Difference

/-!
The unit torus and its centered physical cell. We use the half-open square
only to transfer area and almost-everywhere identities. The closed outer
body of the example lies strictly inside the open square.
-/

noncomputable section
namespace Milton.P7

open Set Metric Filter MeasureTheory
open scoped Topology

def square : Set Plane := {x | ∀ i, -(1/2:ℝ) < x i ∧ x i < 1/2}

def box : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ => Set.Ioc (-(1/2:ℝ)) (-(1/2:ℝ) + 1)

def tile : Set Plane := WithLp.ofLp ⁻¹' box

def reprPt (z : T) : Plane := WithLp.toLp 2 fun i =>
  ((AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ)) (z i)).val)

lemma mem_tile {x : Plane} : x ∈ tile ↔ ∀ i, -(1/2:ℝ) < x i ∧ x i ≤ 1/2 := by
  change (∀ i ∈ (Set.univ : Set (Fin 2)), x i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)) ↔ _
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num]
  simp only [Set.mem_univ, forall_true_left, mem_Ioc]

lemma square_tile : square ⊆ tile :=
  fun _ hx => mem_tile.mpr fun i => ⟨(hx i).1, (hx i).2.le⟩

lemma box_measurable : MeasurableSet box :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma tile_measurable : MeasurableSet tile :=
  box_measurable.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma reprPt_mem (z : T) : reprPt z ∈ tile :=
  fun i _ => (AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ)) (z i)).property

@[simp] lemma projected_reprPt (z : T) : projected (reprPt z) = z := by
  funext i
  exact AddCircle.coe_equivIoc

lemma projected_inj : Set.InjOn projected tile := by
  intro x hx y hy he
  ext i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1:ℝ))
    (hx i (mem_univ _)) (hy i (mem_univ _))).mp (congrFun he i)

lemma reprPt_projected {x : Plane} (hx : x ∈ tile) : reprPt (projected x) = x :=
  projected_inj (reprPt_mem _) hx (projected_reprPt _)

@[simp] lemma projected_add (x y : Plane) : projected (x+y) = projected x + projected y := by
  funext i
  exact AddCircle.coe_add _ _ _

@[simp] lemma projected_sub (x y : Plane) : projected (x-y) = projected x - projected y := by
  funext i
  exact AddCircle.coe_sub _ _ _

@[simp] lemma projected_zero : projected 0 = 0 := by
  funext i
  exact AddCircle.coe_zero _

@[simp] lemma projected_neg (x : Plane) : projected (-x) = -projected x := by
  simpa only [projected_zero, zero_sub] using projected_sub 0 x

@[simp] lemma projected_dir (i : Fin 2) : projected (dir i) = 0 := by
  funext j
  change ((dir i j : ℝ) : UnitAddCircle) = 0
  rw [dir_apply]
  split
  · exact AddCircle.coe_period _
  · exact AddCircle.coe_zero _

lemma projected_continuous : Continuous projected := by
  exact continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (PiLp.continuous_apply _ _ i)

lemma projected_open : IsOpenMap projected := by
  let q : Fin 2 → ℝ → UnitAddCircle := fun _ x => (x : UnitAddCircle)
  have ho : IsOpenMap (Pi.map q) := IsOpenMap.piMap
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact ho.comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap

lemma projected_quotient : Topology.IsQuotientMap projected :=
  projected_open.isQuotientMap projected_continuous fun z => ⟨reprPt z, projected_reprPt z⟩

lemma projected_preserving :
    MeasurePreserving projected (volume.restrict tile) volume := by
  let q : Fin 2 → ℝ → UnitAddCircle := fun _ x => (x : UnitAddCircle)
  have hπ : MeasurePreserving (Pi.map q) (volume.restrict box) volume := by
    rw [box, volume_pi, Measure.restrict_pi_pi, volume_pi]
    apply measurePreserving_pi _ _ (f := q)
    intro i
    have hc := AddCircle.measurePreserving_mk 1 (-(1/2:ℝ))
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hc
    exact hc
  exact hπ.comp ((PiLp.volume_preserving_ofLp (Fin 2)).restrict_preimage box_measurable)

lemma reprPt_measurable : Measurable reprPt := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 (-(1/2:ℝ))).measurable.comp (measurable_pi_apply i)))

lemma reprPt_preserving : MeasurePreserving reprPt volume (volume.restrict tile) := by
  refine ⟨reprPt_measurable, ?_⟩
  have he : reprPt ∘ projected =ᵐ[volume.restrict tile] id := by
    filter_upwards [ae_restrict_mem tile_measurable] with x hx
    exact reprPt_projected hx
  rw [← projected_preserving.map_eq, Measure.map_map reprPt_measurable projected_preserving.measurable,
    Measure.map_congr he, Measure.map_id]

lemma projected_mem_iff {s : Set Plane} (hs : s ⊆ tile) {x : Plane} (hx : x ∈ tile) :
    projected x ∈ projected '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← projected_inj (hs hy) hx he]
  · exact fun h => mem_image_of_mem _ h

lemma projected_volume {s : Set Plane} (hs : s ⊆ tile) (hm : MeasurableSet s) :
    volume (projected '' s) = volume s := by
  have he : projected '' s = reprPt ⁻¹' s := by
    ext y
    simpa only [projected_reprPt, mem_preimage] using projected_mem_iff hs (reprPt_mem y)
  rw [he, reprPt_preserving.measure_preimage hm.nullMeasurableSet, Measure.restrict_apply hm,
    inter_eq_left.mpr hs]

lemma projected_ae {P : T → Prop} (h : ∀ᵐ x : Plane, x ∈ tile → P (projected x)) :
    ∀ᵐ z : T, P z := by
  have h' : ∀ᵐ x : Plane ∂volume.restrict tile, P (projected x) :=
    (ae_restrict_iff' tile_measurable).mpr h
  simpa only [projected_reprPt] using reprPt_preserving.quasiMeasurePreserving.ae h'

lemma tile_norm_le {x : Plane} (hx : x ∈ tile) : ‖x‖ ≤ 1 := by
  have h (i) : ‖x i‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(mem_tile.mp hx i).1.le, (mem_tile.mp hx i).2⟩
  have e := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at e
  nlinarith [h 0, h 1, norm_nonneg (x 0), norm_nonneg (x 1)]

lemma tile_bounded : Bornology.IsBounded tile := by
  refine (Metric.isBounded_closedBall (x := (0:Plane)) (r := 1)).subset ?_
  intro x hx
  simpa [mem_closedBall] using tile_norm_le hx

lemma nearest_tile {x : Plane} (hx : x ∈ tile) (y : Plane) (he : projected x = projected y) :
    ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have h : |x i| ≤ |(1:ℝ)| / 2 := by
    rw [abs_one]
    exact abs_le.mpr ⟨(mem_tile.mp hx i).1.le, (mem_tile.mp hx i).2⟩
  have hx' : ‖(x i : UnitAddCircle)‖ = |x i| :=
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr h
  have hxy : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun he i
  rw [Real.norm_eq_abs, ← hx', hxy]
  exact pow_le_pow_left₀ (norm_nonneg _) QuotientAddGroup.norm_mk_le_norm 2

lemma PeriodicOnPlane.eq {f : Plane → ℝ} (hf : PeriodicOnPlane f)
    {x y : Plane} (he : projected x = projected y) : f x = f y := by
  have h := hf (x-y) (by rw [projected_sub, he, sub_self]) y
  rwa [add_sub_cancel] at h

lemma PeriodicOnPlane.repr {f : Plane → ℝ} (hf : PeriodicOnPlane f) (x : Plane) :
    f (reprPt (projected x)) = f x := hf.eq (projected_reprPt _)

lemma PeriodicOnPlane.continuous {f : Plane → ℝ} (hf : PeriodicOnPlane f) (h : Continuous f) :
    Continuous (f ∘ reprPt) := by
  apply projected_quotient.continuous_iff.mpr
  convert h using 1
  exact funext hf.repr

end Milton.P7
