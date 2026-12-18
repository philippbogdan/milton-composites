import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Real parts of finite character sums uniformly approximate real continuous data. -/

noncomputable section
namespace Milton.Periodic

open UnitAddTorus

theorem real_uniform {ι : Type*} [Fintype ι] (F : C(UnitAddTorus ι, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Submodule.span ℂ (Set.range (mFourier (d := ι))),
      ∀ x, |(q x).re - F x| < ε := by
  let G : C(UnitAddTorus ι, ℂ) := ⟨fun x => F x, Complex.continuous_ofReal.comp F.continuous⟩
  have hG : G ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := ι)))) : Set C(UnitAddTorus ι, ℂ)) := by
    change G ∈ (Submodule.span ℂ (Set.range (mFourier (d := ι)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp hG ε hε
  refine ⟨q, hq, fun x => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist x).trans_lt
    (show dist q G < ε by rwa [dist_comm])
  rw [dist_eq_norm] at h
  exact (Complex.abs_re_le_norm (q x - G x)).trans_lt h

end Milton.Periodic
