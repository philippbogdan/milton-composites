import Milton.P8.Jump
import Milton.P8.Tensor
import Milton.Common.HullCompact

/-!
A projection and its residual lie in the two complementary jump spaces.
For a unit normal this condition has a closed graph. Thus the projections
form a compact set, as does their finite convex hull.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {R : Tensor d}

private def tractionV (n : X d) (F : V d) (i : Fin d) : ℝ :=
  ∑ j, F.val (i,j) * n j

/-- If F = a ⊙ n then a = 2Fn - (n ⋅ Fn)n. -/
private def recoverJump (n : X d) (F : V d) (i : Fin d) : ℝ :=
  2 * tractionV n F i - (∑ j, tractionV n F j * n j) * n i

private theorem recoverJump_eq {n a : X d} (hn : unitNormal n)
    {F : V d} (hF : ∀ i j, F.val (i,j) = (a i * n j + n i * a j) / 2) :
    recoverJump n F = a := by
  let b := ∑ j, a j * n j
  have ht (i) : 2 * tractionV n F i = a i + n i * b := by
    calc
      _ = ∑ j, (a i * (n j)^2 + n i * (a j * n j)) := by
        rw [tractionV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hF]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, mul_one]
  have hsum : ∑ j, tractionV n F j * n j = b := by
    have h2 : 2 * ∑ j, tractionV n F j * n j = b + b := by
      calc
        _ = ∑ j, (a j * n j + b * (n j)^2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ht]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one]
    linarith
  ext i
  rw [recoverJump, ht, hsum]
  ring

private def jumpCondition (p : Phase) (n : X d) (F : V d) : Prop :=
  match p with
  | .void => ∀ i j, F.val (i,j) =
      (recoverJump n F i * n j + n i * recoverJump n F j) / 2
  | .rigid => ∀ i, tractionV n F i = 0

private theorem jumpCondition_iff (p : Phase) {n : X d} (hn : unitNormal n) (F : V d) :
    jumpCondition p n F ↔ F ∈ jump p n := by
  cases p with
  | void =>
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨a, ha⟩
      simp only [jumpCondition, recoverJump_eq hn ha]
      exact ha
  | rigid => exact (mem_orthogonal_strainJump n F).symm

private theorem isClosed_jumpCondition {α : Type*} [TopologicalSpace α] (p : Phase)
    {n : α → X d} {F : α → V d} (hn : Continuous n) (hF : Continuous F) :
    IsClosed {x | jumpCondition p (n x) (F x)} := by
  have hN (i) : Continuous (fun x => n x i) := (continuous_apply i).comp hn
  have hE (i j) : Continuous (fun x => (F x).val (i,j)) :=
    (PiLp.continuous_apply 2 _ (i,j)).comp hF.subtype_val
  have ht (i) : Continuous (fun x => tractionV (n x) (F x) i) :=
    continuous_finsetSum _ fun j _ => (hE i j).mul (hN j)
  have ha (i) : Continuous (fun x => recoverJump (n x) (F x) i) :=
    (continuous_const.mul (ht i)).sub
      ((continuous_finsetSum _ fun j _ => (ht j).mul (hN j)).mul (hN i))
  cases p with
  | void =>
    simp only [jumpCondition, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (hE i j) ((((ha i).mul (hN j)).add ((hN i).mul (ha j))).div_const _)
  | rigid =>
    simp only [jumpCondition, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (ht i) continuous_const

theorem mem_map_iff_inverse (hR : pd R) (K : Submodule ℝ (V d)) (x : V d) :
    x ∈ K.map R.toLinearMap ↔ R.inverse x ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change R.inverse (R y) ∈ K
    rwa [inverse_apply hR]
  · exact fun h => ⟨_, h, apply_inverse hR x⟩

theorem mem_map_orthogonal_iff (hR : pd R) (K : Submodule ℝ (V d)) (x : V d) :
    x ∈ (K.map R.toLinearMap)ᗮ ↔ R x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h y hy
    rw [hR.1]
    exact h _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    change ⟪R y, x⟫_ℝ = 0
    rw [← hR.1]
    exact h _ hy

private theorem direction_iff (p : Phase) (hR : pd R)
    {n : X d} (hn : unitNormal n) (P : Tensor d) :
    direction p R n = P ↔ ∀ x,
      jumpCondition p.other n (R (P x)) ∧ jumpCondition p n (R.inverse (x - P x)) := by
  let K := (jump p n).map R.toLinearMap
  simp only [jumpCondition_iff _ hn, ← jump_orthogonal, ← mem_map_orthogonal_iff hR,
    ← mem_map_iff_inverse hR]
  constructor
  · rintro rfl x
    refine ⟨Kᗮ.starProjection_apply_mem x, ?_⟩
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) x
    rwa [Submodule.orthogonal_orthogonal] at h
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.eq_starProjection_of_mem_orthogonal (K := Kᗮ) (h x).1
      (by rw [Submodule.orthogonal_orthogonal]; exact (h x).2)

theorem direction_norm_le (p : Phase) (R : Tensor d) (n : X d) :
    ‖direction p R n‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

theorem isClosed_unitNormal (d : ℕ) : IsClosed {n : X d | unitNormal n} :=
  isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

theorem unitNormal_norm_le {n : X d} (hn : unitNormal n) : ‖n‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)).trans_eq hn

set_option maxHeartbeats 600000 in
theorem directions_isCompact (p : Phase) (hR : pd R) :
    IsCompact (direction p R '' {n | unitNormal n}) := by
  let S := {v : X d × Tensor d | unitNormal v.1 ∧ direction p R v.1 = v.2}
  have he : S = {v : X d × Tensor d | unitNormal v.1 ∧ ∀ x,
      jumpCondition p.other v.1 (R (v.2 x)) ∧ jumpCondition p v.1 (R.inverse (x - v.2 x))} := by
    ext v
    simp only [S, mem_ofPred_eq]
    exact and_congr_right fun h => direction_iff p hR h v.2
  have hcl : IsClosed S := by
    rw [he, ofPred_and, ofPred_forall]
    apply ((isClosed_unitNormal d).preimage continuous_fst).inter
    apply isClosed_iInter
    intro x
    rw [ofPred_and]
    have ht : Continuous (fun v : X d × Tensor d => v.2 x) :=
      continuous_snd.clm_apply continuous_const
    exact (isClosed_jumpCondition _ continuous_fst (R.continuous.comp ht)).inter
      (isClosed_jumpCondition _ continuous_fst (R.inverse.continuous.comp (continuous_const.sub ht)))
  have hc : IsCompact S := by
    have h1 : IsCompact (Metric.closedBall (0 : X d) 1) := isCompact_closedBall _ _
    let _ : ProperSpace (Tensor d) := FiniteDimensional.proper ℝ (Tensor d)
    have h2 : IsCompact (Metric.closedBall (0 : Tensor d) 1) := isCompact_closedBall _ _
    refine (h1.prod h2).of_isClosed_subset hcl ?_
    rintro ⟨n, P⟩ ⟨hn, hP⟩
    change unitNormal n at hn
    change direction p R n = P at hP
    subst P
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact unitNormal_norm_le hn
    · exact (dist_zero_right (direction p R n)).trans_le (direction_norm_le p R n)
  have hr : direction p R '' {n | unitNormal n} = Prod.snd '' S := by
    ext P
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, _⟩, ⟨hn, rfl⟩, rfl⟩
    · rintro ⟨⟨n, Q⟩, ⟨hn, hQ⟩, rfl⟩
      exact ⟨n, hn, hQ⟩
  rw [hr]
  exact hc.image continuous_snd

theorem moments_isCompact (p : Phase) (hR : pd R) : IsCompact (moments p R) :=
  compact_convexHull (E := Tensor d) (s := direction p R '' {n | unitNormal n})
    (directions_isCompact p hR)

end Milton.P8
