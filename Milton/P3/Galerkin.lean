import Milton.Defs.P3
import Milton.P6.Waves

/-!
The electric and current trials obey the exact differential constraints.
Fourier partial sums approximate arbitrary weak cell fields in L².
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6 UnitAddTorus
open scoped Topology Classical Milton.P6 InnerProductSpace

/-- Include the continuous trial fields in the physical Hilbert space. -/
def embed : Field →ₗ[ℂ] W where
  toFun u := WithLp.toLp 2 fun i => ContinuousMap.toLp 2 (volume : Measure T) ℂ (u i)
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact map_add (ContinuousMap.toLp 2 (volume : Measure T) ℂ) (u i) (v i)
  map_smul' c u := by
    apply PiLp.ext
    intro i
    exact map_smul (ContinuousMap.toLp 2 (volume : Measure T) ℂ) c (u i)

theorem embed_apply (u : Field) (i : Fin 3) :
    ∀ᵐ x : T, embed u i x = u i x :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (u i)

theorem embed_mean (u : Field) (i : Fin 3) :
    mean (embed u) i = ∫ x : T, u i x :=
  integral_congr_ae (embed_apply u i)

theorem embed_wave (k : Freq) (a : Vec) (i : Fin 3) :
    embed (wave k a) i = a i • mode k :=
  map_smul (ContinuousMap.toLp 2 (volume : Measure T) ℂ) (a i) (mFourier k)

theorem embed_constant (a : Vec) : embed (wave 0 a) = load a := by
  apply PiLp.ext
  intro i
  rw [embed_wave, mode_zero]
  change a i • Lp.constL 2 (volume : Measure T) ℂ 1 = Lp.constL 2 (volume : Measure T) ℂ (a i)
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The physical gradient space is exactly the closure of the voltage trials. -/
theorem voltage_closure : (voltage.map embed).topologicalClosure = G := by
  let v (k : Freq) := wave k fun i => (k i : ℂ)
  have e : embed ∘ v =
      fun k : Freq => (WithLp.toLp 2 fun i => (k i : ℂ) • mode k : W) := by
    funext k
    apply PiLp.ext
    exact fun i => embed_wave k _ i
  change ((Submodule.span ℂ (range v)).map embed).topologicalClosure = _
  rw [Submodule.map_span, ← Set.range_comp, e]
  rfl

theorem voltage_valid {u : Field} {e : Vec} (hu : u - wave 0 e ∈ voltage) :
    embed u - load e ∈ G := by
  rw [← voltage_closure]
  exact Submodule.le_topologicalClosure _ (Submodule.mem_map.mpr
    ⟨_,hu,by rw [map_sub, embed_constant]⟩)

private theorem balanced_mode (k : Freq) (a : Vec) (ha : (∑ i, (k i : ℂ) * a i) = 0) :
    embed (wave k a) ∈ Gᗮ := by
  unfold G
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,rfl⟩ := hu
    rw [PiLp.inner_apply]
    simp only [embed_wave, inner_smul_left, inner_smul_right, map_intCast]
    by_cases he : l = k
    · subst l
      simpa only [inner_self_eq_norm_sq_to_K, mode_norm, RCLike.ofReal_one, one_pow, mul_one, mul_comm] using ha
    · simp [mode_inner he]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

theorem balanced_valid {u : Field} (hu : u ∈ balanced) : embed u ∈ Gᗮ := by
  have h : balanced.map embed ≤ Gᗮ := by
    rw [balanced, Submodule.map_span_le]
    rintro u ⟨k,a,ha,rfl⟩
    exact balanced_mode k a ha
  exact h (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)

private def coeff (J : W) (k : Freq) (i : Fin 3) : ℂ := ⟪mode k, J i⟫_ℂ

private theorem coeff_balanced {J : W} (hJ : J ∈ Gᗮ) (k : Freq) :
    (∑ i, (k i : ℂ) * coeff J k i) = 0 := by
  have h := (Submodule.mem_orthogonal _ _).mp hJ _ (polar_mode_mem k)
  rw [PiLp.inner_apply] at h
  simpa only [polar_apply, inner_smul_left, map_intCast, coeff] using h

private theorem sum_modes (J : W) : HasSum (fun k => embed (wave k (coeff J k))) J := by
  have hs (i : Fin 3) : HasSum (fun k => coeff J k i • mode k) (J i) := by
    have h := (mFourierBasis (d := Fin 3)).hasSum_repr (J i)
    simpa only [HilbertBasis.repr_apply_apply, coe_mFourierBasis, coeff, mode] using h
  have hs' : HasSum (fun k => ∑ i, axis i (coeff J k i • mode k))
      (∑ i, axis i (J i)) :=
    hasSum_sum (f := fun i k => axis i (coeff J k i • mode k)) fun i _ =>
      (hs i).map (axis i) (axis i).continuous
  have he (k : Freq) : (∑ i, axis i (coeff J k i • mode k)) = embed (wave k (coeff J k)) := by
    simpa only [embed_wave] using sum_axis (embed (wave k (coeff J k)))
  simp_rw [he, sum_axis] at hs'
  exact hs'

theorem balanced_dense {J : W} (hJ : J ∈ Gᗮ) :
    J ∈ (balanced.map embed).topologicalClosure := by
  rw [← (sum_modes J).tsum_eq]
  apply tsum_mem (Submodule.isClosed_topologicalClosure _)
  intro k
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨k, coeff J k, coeff_balanced hJ k, rfl⟩, rfl⟩

/-- Approximate the two exact fields simultaneously by finite trials. -/
theorem trial_approx {e : Vec} {E J : W} (he : E - load e ∈ G) (hj : J ∈ Gᗮ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Trial, u.E - wave 0 e ∈ voltage ∧ u.J ∈ balanced ∧
      ‖E - embed u.E‖ < δ ∧ ‖J - embed u.J‖ < δ := by
  rw [← voltage_closure] at he
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := Metric.mem_closure_iff.mp he δ hδ
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := Metric.mem_closure_iff.mp (balanced_dense hj) δ hδ
  refine ⟨⟨v + wave 0 e, u⟩, ?_, hu, ?_, ?_⟩
  · change v + wave 0 e - wave 0 e ∈ voltage
    rw [add_sub_cancel_right]
    exact hv
  · change ‖E - embed (v + wave 0 e)‖ < δ
    rw [map_add, embed_constant, add_comm, ← sub_sub]
    rwa [dist_eq_norm] at hv'
  · rwa [dist_eq_norm] at hu'

end Milton.P3
