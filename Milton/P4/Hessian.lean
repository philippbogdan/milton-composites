import Milton.P4.BoxGrad

/-! Fourier characterization of gradients and the columns of a periodic
Hessian on the doubled centred box. -/
noncomputable section
namespace Milton.P4.Potential
open Milton.P6 MeasureTheory Set UnitAddTorus
open scoped Milton.P6 InnerProductSpace Topology

theorem axis_inner (i : Fin 3) (u : H) (v : W) :
    ⟪axis i u, v⟫_ℂ = ⟪u, v i⟫_ℂ := by
  rw [← inner_conj_symm, inner_axis, inner_conj_symm]

theorem gradient_symbol {v : W} (hv : v ∈ G) (k : Freq) :
    ∃ c : ℂ, ∀ i, ⟪mode k, v i⟫_ℂ = (k i : ℂ)*c := by
  by_cases he : k = 0
  · subst k
    refine ⟨0,fun i => ?_⟩
    have hh := (Submodule.mem_orthogonal _ _).mp (axis_mode_zero_mem i) v hv
    rw [inner_axis] at hh
    rw [mul_zero, ← inner_conj_symm, hh, map_zero]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  change k j ≠ 0 at hj
  have hn : (k j : ℂ) ≠ 0 := by exact_mod_cast hj
  refine ⟨⟪mode k, v j⟫_ℂ / (k j : ℂ), fun i => ?_⟩
  have ha := (Submodule.mem_orthogonal _ _).mp (skew_mode_mem j i k) v hv
  have hb : ⟪skew j i k (mode k), v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ha, map_zero]
  rw [skew_apply, inner_sub_left, inner_smul_left, inner_smul_left,
    axis_inner, axis_inner, map_intCast, map_intCast] at hb
  rw [← mul_div_assoc, eq_div_iff hn, mul_comm]
  exact sub_eq_zero.mp hb

theorem gradient_of_symbol (v : W)
    (h : ∀ k : Freq, ∃ c : ℂ, ∀ i, ⟪mode k, v i⟫_ℂ = (k i : ℂ)*c) : v ∈ G := by
  have hs (i : Fin 3) : HasSum (fun k => ⟪mode k, v i⟫_ℂ • mode k) (v i) := by
    simpa only [HilbertBasis.repr_apply_apply, coe_mFourierBasis, mode] using
      (mFourierBasis (d := Fin 3)).hasSum_repr (v i)
  have ha : HasSum (fun k => ∑ i, axis i (⟪mode k, v i⟫_ℂ • mode k))
      (∑ i, axis i (v i)) :=
    hasSum_sum (f := fun i k => axis i (⟪mode k, v i⟫_ℂ • mode k)) fun i _ =>
      (hs i).map (axis i) (axis i).continuous
  rw [sum_axis] at ha
  rw [← ha.tsum_eq]
  apply tsum_mem (Submodule.isClosed_topologicalClosure _)
  intro k
  obtain ⟨c,hc⟩ := h k
  have he : (∑ i, axis i (⟪mode k, v i⟫_ℂ • mode k)) = c • polar k (mode k) := by
    rw [← sum_axis (polar k (mode k)), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i, mul_comm, mul_smul, polar_apply, map_smul]
  rw [he]
  exact G.smul_mem _ (polar_mode_mem k)

theorem coeff_int (k : Freq) (v : H) :
    ⟪mode k, v⟫_ℂ = ∫ x : T, mFourier (-k) x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 k] with x hx
  simp only [mode, hx, RCLike.inner_apply', mFourier_neg]

theorem continuous_rep {A : X → Mat} (hA : Continuous A) (j : Fin 3) :
    ∃ v : W, Represents (fun x => A (q x)) j v := by
  let g (i : Fin 3) := fun x : X => (A x i j : ℂ)
  have hg (i) : Continuous (g i) :=
    Complex.continuous_ofReal.comp ((continuous_apply_apply i j).comp hA)
  have hmem (i) : MemLp (g i ∘ q) 2 (volume : Measure T) := by
    obtain ⟨B,hB⟩ := (show IsCompact cube from isCompact_Icc).exists_bound_of_continuousOn
      (hg i).continuousOn
    exact MemLp.of_bound ((hg i).measurable.comp q_measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => hB _ (q_mem x))
  refine ⟨WithLp.toLp 2 (fun i => (hmem i).toLp (g i ∘ q)), fun i => ?_⟩
  exact (hmem i).coeFn_toLp

theorem gradient {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) (hm : Match Ψ) (j : Fin 3) :
    ∃ v ∈ G, Represents (fun x => hess Ψ (q x)) j v := by
  obtain ⟨v,hv⟩ := continuous_rep (hess_continuous h) j
  refine ⟨v, gradient_of_symbol v ?_, hv⟩
  let f := fun y => fderiv ℝ Ψ y (Pi.single j 1)
  have hf : ContDiff ℝ 1 f := (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hp : Faces f := fun x hx i e => congrArg (fun L : X →L[ℝ] ℝ => L (Pi.single j 1))
    (hm x hx i e)
  intro k
  refine ⟨(Real.pi : ℂ) * Complex.I * ∫ x : T, mFourier (-k) x * (f (q x) : ℂ), fun i => ?_⟩
  rw [coeff_int, ← box_partial f hf hp k i]
  apply integral_congr_ae
  filter_upwards [hv i] with x hx
  rw [hx]
  rfl

end Milton.P4.Potential
