import Milton.P8.PatchFacts
import Milton.P8.Work

/-! Linear changes of physical coordinates preserve normalized averages.
No orientation or covolume restriction is needed. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set

variable {d : ℕ} {L : Lattice d}

theorem period_trans (L e : Lattice d) :
    periodMeasure (L.trans e) = Measure.map e (periodMeasure L) := by
  unfold periodMeasure
  rw [Measure.map_map e.continuous.measurable L.continuous.measurable]
  rfl

theorem period_trans_symm (L e : Lattice d) :
    Measure.map e.symm (periodMeasure (L.trans e)) = periodMeasure L := by
  rw [← period_trans]
  congr 1
  exact ContinuousLinearEquiv.ext <| funext fun x => e.symm_apply_apply (L x)

theorem ae_trans (e : Lattice d) {P : X d → Prop} :
    (∀ᵐ x ∂periodMeasure (L.trans e), P x) ↔ ∀ᵐ x ∂periodMeasure L, P (e x) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [period_trans,he.ae_map_iff]

theorem real_trans (L e : Lattice d) (K : Set (X d)) :
    (periodMeasure (L.trans e)).real (e '' K) = (periodMeasure L).real K := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [measureReal_def,measureReal_def,period_trans, he.map_apply,
    preimage_image_eq _ e.injective]

theorem open_trans (L e : Lattice d) : openPeriod (L.trans e) = e '' openPeriod L := by
  unfold openPeriod
  rw [image_image]
  rfl

theorem periodic_trans {α β : Type*} (e : Lattice d) {f : X d → α}
    (hf : periodic L f) (g : α → β) :
    periodic (L.trans e) (fun x => g (f (e.symm x))) := by
  intro n x
  simp only [ContinuousLinearEquiv.trans_apply,map_add,e.symm_apply_apply,hf n _]

theorem periodic_back {α β : Type*} (e : Lattice d) {f : X d → α}
    (hf : periodic (L.trans e) f) (g : α → β) :
    periodic L (fun x => g (f (e x))) := by
  intro n x
  simp only [map_add]
  exact congrArg g (hf n (e x))

variable {E : Type} [NormedAddCommGroup E]

theorem memLp_trans (e : Lattice d) {f : X d → E} (hf : MemLp f 2 (periodMeasure L)) :
    MemLp (fun x => f (e.symm x)) 2 (periodMeasure (L.trans e)) := by
  rw [← period_trans_symm L e] at hf
  exact (memLp_map_measure_iff hf.aestronglyMeasurable
    e.symm.continuous.measurable.aemeasurable).mp hf

theorem memLp_back (e : Lattice d) {f : X d → E} (hf : MemLp f 2 (periodMeasure (L.trans e))) :
    MemLp (fun x => f (e x)) 2 (periodMeasure L) := by
  rw [period_trans] at hf
  exact (memLp_map_measure_iff hf.aestronglyMeasurable
    e.continuous.measurable.aemeasurable).mp hf

theorem integral_trans [NormedSpace ℝ E] (L e : Lattice d) (f : X d → E) :
    (∫ x, f x ∂periodMeasure (L.trans e)) = ∫ x, f (e x) ∂periodMeasure L := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [period_trans,he.integral_map]

theorem integral_back [NormedSpace ℝ E] (L e : Lattice d) (f : X d → E) :
    (∫ x, f (e.symm x) ∂periodMeasure (L.trans e)) = ∫ x, f x ∂periodMeasure L := by
  rw [integral_trans]
  simp only [e.symm_apply_apply]

end Milton.P9
