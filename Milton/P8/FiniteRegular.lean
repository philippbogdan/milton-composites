import Milton.P8.PatchMeasure

/-! A finite (d−1)-dimensional interface inside the closed period
is null for the full cell average. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {c : Cell d}

theorem finiteInterface.regular (h : finiteInterface c) :
    c.avg (frontier c.solid) = 0 := by
  have hdim : (d : ℝ) - 1 < d := sub_lt_self _ one_pos
  have ha : volume (frontier c.solid ∩ c.lattice '' closedCube d) = 0 := by
    have he := hausdorffMeasure_pi_real (ι := Fin d)
    rw [Fintype.card_fin] at he
    rw [← he]
    exact (Measure.hausdorffMeasure_zero_or_top hdim _).resolve_right h.2.ne
  rw [Cell.avg,periodMeasure_apply,openPeriod,measure_mono_null
    (inter_subset_inter Subset.rfl (image_mono (openCube_subset d))) ha,ENNReal.zero_div]

end Milton.P8
