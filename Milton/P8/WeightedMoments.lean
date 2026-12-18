import Milton.P8.Moments

/-!
Infinite nonnegative weights still select one element of the *finite*
moment hull. Normalize the finite partial sums before passing to the limit.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {R M : Tensor d}
variable {ι : Type*} {w : ι → ℝ} {s : ℝ}

theorem weighted_moment_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hS : IsCompact (convexHull ℝ S)) (z : ι → E)
    (hz : ∀ i, z i ∈ S) (hb : ∀ i, ‖z i‖ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w s) (hp : 0 < s) :
    ∃ M ∈ convexHull ℝ S, HasSum (fun i => w i • z i) (s • M) := by
  let f := fun i => w i • z i
  have hsum : Summable f := by
    refine Summable.of_norm_bounded hs.summable fun i => ?_
    exact (norm_smul_of_nonneg (hw i) (z i)).trans_le
      (mul_le_of_le_one_right (hw i) (hb i))
  let M := s⁻¹ • ∑' i, f i
  refine ⟨M, ?_, ?_⟩
  · have ht : Tendsto (fun t : Finset ι => ∑ i ∈ t, w i) atTop (𝓝 s) := hs
    have ht' : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i) atTop (𝓝 (∑' i, f i)) :=
      hsum.hasSum
    apply hS.isClosed.mem_of_tendsto ((ht.inv₀ hp.ne').smul ht')
    filter_upwards [ht.eventually_const_lt hp] with t ht
    exact t.centerMass_mem_convexHull (z := z) (s := S) (fun i _ => hw i) ht
      (fun i _ => hz i)
  · rw [show s • M = ∑' i, f i from smul_inv_smul₀ hp.ne' _]
    exact hsum.hasSum

theorem weighted_moment (hR : pd R) (p : Phase) (n : ι → X d)
    (hn : ∀ i, unitNormal (n i)) (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum w s) (hp : 0 < s) :
    ∃ M ∈ moments p R, HasSum (fun i => w i • direction p R (n i)) (s • M) := by
  have hK := moments_isCompact p hR
  unfold moments at hK ⊢
  refine weighted_moment_general (E := Tensor d) (z := fun i => direction p R (n i)) ?_ ?_ ?_ hw hs hp
  · exact hK
  · exact fun i => ⟨n i, hn i, rfl⟩
  · exact fun i => direction_norm_le p R (n i)

theorem quad_functional (U : V d) :
    ∃ T : Tensor d →L[ℝ] ℝ, ∀ M, T M = quad M U :=
  ⟨(innerSL ℝ U).comp (ContinuousLinearMap.apply ℝ (V d) U), fun _ => rfl⟩

theorem sum_direction_remainder (n : ι → X d) (hs : HasSum w s)
    (hM : HasSum (fun i => w i • direction p R (n i)) (s • M)) (U : V d) :
    HasSum (fun i => w i * (⟪U,U⟫_ℝ - quad (direction p R (n i)) U))
      (s * (⟪U,U⟫_ℝ - quad M U)) := by
  obtain ⟨T,hT⟩ := quad_functional U
  have h := T.hasSum hM
  simp only [hT, quad_smul] at h
  simp only [mul_sub]
  exact (hs.mul_right _).sub h

end Milton.P8
