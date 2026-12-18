import Milton.P6.Direction

/-!
The fast repetition of a cell with an arbitrary phase shift preserves
normalized volume. A nonzero integer dilation is a surjective homomorphism.
-/
noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory Set
open scoped Milton.P6 Classical

theorem dilate_preserving (t : T) (n : ℕ) :
    MeasurePreserving (fun x : T => (n+1) • x + t) volume volume := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
    change (AddCircle.haarAddCircle (T := (1:ℝ))).IsAddHaarMeasure
    infer_instance
  let : (volume : Measure T).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle))).IsAddHaarMeasure
    infer_instance
  let a : T →+ T := AddMonoidHom.mk' (fun x => (n+1) • x) (by
    intro x y
    rw [smul_add])
  have ha : Continuous a := by
    change Continuous fun x : T => (n+1) • x
    fun_prop
  have hs : Function.Surjective a := by
    intro y
    choose z hz using fun i => DivisibleBy.surjective_smul UnitAddCircle ℤ
      (show ((n+1:ℕ):ℤ) ≠ 0 by omega) (y i)
    refine ⟨z, funext fun i => ?_⟩
    change (n+1) • z i = y i
    simpa only [natCast_zsmul] using hz i
  let := Measure.isAddHaarMeasure_map_of_isFiniteMeasure (volume : Measure T) a ha hs
  have he : MeasurePreserving a volume volume := by
    refine ⟨ha.measurable, ?_⟩
    apply Eq.trans _ (Measure.addHaarMeasure_unique (volume : Measure T) ⊤).symm
    apply Eq.trans (Measure.addHaarMeasure_unique (Measure.map a volume) ⊤)
    rw [TopologicalSpace.PositiveCompacts.coe_top, Measure.map_apply ha.measurable MeasurableSet.univ,
      Set.preimage_univ]
  exact (measurePreserving_add_right (volume : Measure T) t).comp he

end Milton.P4
