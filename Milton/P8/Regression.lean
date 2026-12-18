import Milton.Targets.P8
import Milton.P8.Root

/-! The block constraint alone admits a negative tensor, for every solid
law, phase and interior fraction. Positivity follows from the original
cell energy and persists under both kinds of closure. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace
variable {d : ℕ} {p : Phase} {A D M R : Tensor d} {f : ℝ}

theorem energy_nonneg (hD : pd D) (c : Cell d) (z : Field d) : 0 ≤ energy c D z :=
  integral_nonneg fun x => (pd_psd hD).2 (z x)

theorem response_psd {c : Cell d} (hD : pd D) (hA : response c p D A) : psd A := by
  refine ⟨hA.1, fun F => (hA.2 F).2 ?_⟩
  rintro r ⟨z, _, rfl⟩
  exact energy_nonneg hD c z

theorem continuous_entry (x y : V d) :
    Continuous (fun A : Tensor d => ⟪x,A y⟫_ℝ) :=
  continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem continuous_quad (x : V d) : Continuous (fun A : Tensor d => quad A x) :=
  continuous_entry x x

theorem isClosed_selfAdj : IsClosed {A : Tensor d | selfAdj A} := by
  simp only [selfAdj, ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq (continuous_entry x y)
    ((continuous_id.clm_apply continuous_const).inner continuous_const)

theorem isClosed_psd : IsClosed {A : Tensor d | psd A} := by
  change IsClosed ({A : Tensor d | selfAdj A} ∩ {A | ∀ x, 0 ≤ quad A x})
  apply isClosed_selfAdj.inter
  rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_quad x)

theorem exactClosure_psd (hD : pd D) (hA : A ∈ exactClosure p D f) : psd A := by
  refine closure_minimal ?_ isClosed_psd hA
  rintro B ⟨c, _, hb⟩
  exact response_psd hD hb

theorem joint_psd (hD : pd D) (hA : A ∈ joint p D f) : psd A := by
  have hcl : IsClosed {u : ℝ × Tensor d | psd u.2} :=
    isClosed_psd.preimage continuous_snd
  change (f, A) ∈ closure (regularPairs p D) at hA
  refine closure_minimal ?_ hcl hA
  rintro u ⟨c, _, _, hb⟩
  exact response_psd hD hb

theorem convex_psd : Convex ℝ {A : Tensor d | psd A} := by
  intro A ha B hb a b h₁ h₂ _
  exact psd_add (psd_smul h₁ ha) (psd_smul h₂ hb)

theorem projection_psd (K : Submodule ℝ (V d)) : psd K.starProjection := by
  refine ⟨fun x y => (K.inner_starProjection_left_eq_right x y).symm, fun x => ?_⟩
  have h := K.inner_starProjection_left_eq_right x (K.starProjection x)
  rw [Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)] at h
  rw [quad, ← h]
  exact real_inner_self_nonneg

theorem direction_psd (p : Phase) (R : Tensor d) (n : X d) : psd (direction p R n) :=
  projection_psd _

theorem moment_psd (hm : M ∈ moments p R) : psd M := by
  refine convexHull_min ?_ convex_psd hm
  rintro _ ⟨n, _, rfl⟩
  exact direction_psd p R n

theorem unitNormal_exists (hd : dimOK d) : ∃ n : X d, unitNormal n := by
  have hpos : 0 < d := by rcases hd with rfl | rfl <;> decide
  let i : Fin d := ⟨0, hpos⟩
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [unitNormal, ite_pow]

theorem moments_nonempty (hd : dimOK d) (p : Phase) (R : Tensor d) :
    (moments p R).Nonempty := by
  obtain ⟨n, hn⟩ := unitNormal_exists hd
  exact ⟨_, subset_convexHull ℝ _ (show direction p R n ∈ _ from ⟨n,hn,rfl⟩)⟩

theorem load_nonzero (hd : dimOK d) : ∃ e : V d, e ≠ 0 := by
  have hpos : 0 < d := by rcases hd with rfl | rfl <;> decide
  let i : Fin d := ⟨0, hpos⟩
  refine ⟨sym (fun _ _ => 1), ?_⟩
  intro h
  have hh := congrArg (fun x : V d => x.val (i,i)) h
  change ((1 : ℝ) + 1) / 2 = 0 at hh
  norm_num at hh

theorem negative_not_psd (hd : dimOK d) (hD : pd D) : ¬ psd (-D) := by
  obtain ⟨e, he⟩ := load_nonzero hd
  intro h
  have hn := h.2 e
  rw [quad_neg] at hn
  exact (not_le_of_gt (neg_neg_of_pos (hD.2 e he))) hn

/-- Complete the square without taking an inverse of the moment. -/
theorem block_negative (hD : pd D) (hM : psd M)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (R : Tensor d) : block R f M (-D) := by
  intro Z Y
  have hsq := (pd_psd pd_id).2 (Z + Real.sqrt (1-f) • Y)
  rw [quad_line selfAdj_id, Real.sq_sqrt (sub_nonneg.mpr hf'), quad_id, quad_id,
    ContinuousLinearMap.id_apply] at hsq
  rw [quad_neg, sub_neg_eq_add]
  have hx := (pd_psd hD).2 (R.inverse Z)
  have hy := mul_nonneg hf (hM.2 Y)
  linarith only [hsq, hx, hy]

theorem oldTest_negative (hd : dimOK d) (p : Phase) (hD : pd D)
    (hf : 0 ≤ f) (hf' : f ≤ 1) : oldTest p D f (-D) := by
  obtain ⟨R, hR⟩ := root_exists hD
  obtain ⟨M, hM⟩ := moments_nonempty hd p R
  exact ⟨selfAdj_neg hD.1, R, M, hR, hM, block_negative hD (moment_psd hM) hf hf' R⟩

theorem regression : Regression := by
  intro d hd p D hD f hf hf'
  have hneg := negative_not_psd hd hD
  exact ⟨oldTest_negative hd p hD hf.le hf'.le,
    fun h => hneg h.1, fun h => hneg h.1,
    fun h => hneg (exactClosure_psd hD h), fun h => hneg (joint_psd hD h)⟩

end Milton.P8
