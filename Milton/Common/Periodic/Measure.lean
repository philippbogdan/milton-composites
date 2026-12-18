import Milton.Defs.Elastic
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Pulling normalized Haar measure to an arbitrary physical period. -/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set UnitAddTorus
attribute [local instance] instMeasureSpaceUnitAddCircle

variable {d : ℕ}

def representative (L : Lattice d) (x : UnitAddTorus (Fin d)) : X d :=
  L (measurableEquivPiIoc 0 x).val

def reducePeriod (L : Lattice d) (a : X d) : UnitAddTorus (Fin d) :=
  fun i => (L.symm a i : UnitAddCircle)

theorem reducePeriod_representative (L : Lattice d) (x : UnitAddTorus (Fin d)) :
    reducePeriod L (representative L x) = x := by
  unfold reducePeriod representative
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [← coe_symm_measurableEquivPiIoc_apply]
  exact (measurableEquivPiIoc 0).symm_apply_apply x

theorem reducePeriod_add (L : Lattice d) (x a : X d) :
    reducePeriod L (x+a) = reducePeriod L x + reducePeriod L a := by
  funext i
  simp only [reducePeriod, map_add, Pi.add_apply, AddCircle.coe_add]

theorem periodic.eq_of_reducePeriod_eq {L : Lattice d} {E : Type*} {u : X d → E}
    (hp : periodic L u) {x y : X d} (h : reducePeriod L x = reducePeriod L y) :
    u x = u y := by
  have hm (i : Fin d) : ∃ n : ℤ, (n : ℝ) = L.symm x i - L.symm y i := by
    have he : (L.symm y i : UnitAddCircle) = (L.symm x i : UnitAddCircle) :=
      congrFun h.symm i
    have hm := QuotientAddGroup.eq.mp he
    rw [neg_add_eq_sub] at hm
    simpa using AddSubgroup.mem_zmultiples_iff.mp hm
  choose n hn using hm
  have he : y + L (fun i => (n i : ℝ)) = x := by
    apply L.symm.injective
    ext i
    simp only [map_add, L.symm_apply_apply, Pi.add_apply, hn]
    abel
  exact (he ▸ hp n y)

private theorem halfOpen_measurable (d : ℕ) :
    MeasurableSet {x : X d | ∀ i, x i ∈ Ioc ((0 : X d) i) ((0 : X d) i + 1)} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)

theorem representative_measurableEmbedding (L : Lattice d) :
    MeasurableEmbedding (representative L) := by
  exact L.toHomeomorph.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (halfOpen_measurable d)).comp
    (measurableEquivPiIoc 0).measurableEmbedding)

theorem representative_measurePreserving (L : Lattice d) :
    MeasurePreserving (representative L) volume (periodMeasure L) := by
  let s := {x : X d | ∀ i, x i ∈ Ioc ((0 : X d) i) ((0 : X d) i + 1)}
  let t := Icc (0 : X d) (fun _ => (1 : ℝ))
  have hs : MeasurableSet s := halfOpen_measurable d
  have hst : s ⊆ t := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => by simpa using (hx i).2⟩
  have hsone : volume s = 1 := by
    have he : s = univ.pi (fun _ => Ioc (0 : ℝ) 1) := by
      ext x
      simp [s, Set.mem_pi]
    rw [he, volume_pi, Measure.pi_pi]
    simp
  have htone : volume t = 1 := by
    simp [t, Real.volume_Icc_pi]
  have h := ae_eq_of_subset_of_measure_ge hst (by rw [htone, hsone])
    hs.nullMeasurableSet (by simp [htone])
  refine ⟨(representative_measurableEmbedding L).measurable, ?_⟩
  change Measure.map (L ∘ Subtype.val ∘ (measurableEquivPiIoc 0)) volume =
    Measure.map L (volume.restrict t)
  rw [← Measure.map_map L.continuous.measurable
      (measurable_subtype_coe.comp (measurableEquivPiIoc 0).measurable),
    ← Measure.map_map measurable_subtype_coe (measurableEquivPiIoc 0).measurable,
    (measurePreserving_equivPiIoc 0).map_eq, ← Measure.restrict_congr_set h]
  apply congrArg (Measure.map L)
  have hmap := (MeasurableEmbedding.subtype_coe hs).map_comap volume
  rw [Subtype.range_coe] at hmap
  exact hmap

theorem integral_representative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Lattice d) (u : X d → E) :
    (∫ t, u (representative L t)) = ∫ x, u x ∂periodMeasure L :=
  (representative_measurePreserving L).integral_comp
    (representative_measurableEmbedding L) u

local instance torus_haar : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

theorem integral_add_periodic_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Lattice d} {u : X d → E} (hp : periodic L u) (a : X d) :
    (∫ x, u (x+a) ∂periodMeasure L) = ∫ x, u x ∂periodMeasure L := by
  rw [← integral_representative L (fun x => u (x+a)), ← integral_representative L u,
    ← integral_add_right_eq_self (fun t => u (representative L t)) (reducePeriod L a)]
  apply integral_congr_ae
  filter_upwards with t
  exact hp.eq_of_reducePeriod_eq (by simp only [reducePeriod_add, reducePeriod_representative])

theorem integral_add_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Lattice d} {u : X d → E} (hp : periodic L u)
    (_hi : Integrable u (periodMeasure L)) (a : X d) :
    (∫ x, u (x+a) ∂periodMeasure L) = ∫ x, u x ∂periodMeasure L :=
  integral_add_periodic_univ hp a

end Milton.Elastic
