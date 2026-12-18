import Milton.P11.EdgeAiry

/-! Uniform Hessian and first-jet estimates at the tilted faces. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

private def Dparam (F : ℝ → X 2 → ℝ) (i : Fin 2) (p : ℝ × X 2) :=
  partialX i (F p.1) p.2

private theorem smooth_Dparam {F : ℝ → X 2 → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry F))
    (i : Fin 2) : ContDiff ℝ ∞ (Dparam F i) := by
  let f := fun p : ℝ × X 2 => F p.1
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    exact h.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × X 2) × X 2 => (z.1.1,z.2)))
  exact hf.fderiv_apply (g := Prod.snd) (k := fun _ => Pi.single i 1)
    contDiff_snd contDiff_const (by simp)

private def tiltError (e : Face) (ε : ℝ) (z : X 2) :=
  let v := along e z
  let s := offset e z
  let r := crossCoord ε e z
  ca e.1 * (-3*s) * (r+v)*(r^2+v^2+6)/24 -
    da e.1 / 2 - (3*da e.1*s^2/2 - da e.1*v^2/2 - ca e.1*s*v)

private theorem tiltError_smooth (e : Face) :
    ContDiff ℝ ∞ (Function.uncurry (tiltError e)) := by
  unfold Function.uncurry tiltError crossCoord
  dsimp
  fun_prop

private theorem tiltError_eq (ε : ℝ) (e : Face) :
    edgeG ε quartic e = fun z => baseEdge e z + ε * tiltError e ε z := by
  funext z
  unfold edgeG localQuad tiltError baseEdge quartic crossCoord
  ring

private theorem base_smooth (e : Face) : ContDiff ℝ ∞ (baseEdge e) := by
  rw [← edgeG_zero]
  exact edgeG_smooth 0 (by unfold quartic; fun_prop) e

set_option maxHeartbeats 600000 in
private theorem tilt_close :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ b, Small b → ∀ (e : Face) z, z ∈ hex →
      CloseAt b K (edgeG (b^2) quartic e) (baseEdge e) z := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod compact_hex
  obtain ⟨K,hK,hK'⟩ := compact_bound hk (fun e => Function.uncurry (tiltError e))
    (fun e => (tiltError_smooth e).continuous)
  obtain ⟨M,hM,hM'⟩ := compact_bound hk
    (fun p : Face × Fin 2 => Dparam (tiltError p.1) p.2)
    (fun p => (smooth_Dparam (tiltError_smooth p.1) p.2).continuous)
  refine ⟨max K M,hK.trans (le_max_left _ _),fun b hb e z hz => ?_⟩
  have he : (b^2,z) ∈ (Icc (0:ℝ) 1 ×ˢ hex) :=
    ⟨⟨sq_nonneg _,by linarith [hb.sq,hb.le]⟩,hz⟩
  rw [tiltError_eq]
  constructor
  · rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK' e _ he).trans (le_max_left _ _)) (sq_nonneg _)
  · intro i
    have hs : ContDiff ℝ ∞ (tiltError e (b^2)) :=
      by unfold tiltError crossCoord; dsimp; fun_prop
    rw [partialX_add (base_smooth e) (contDiff_const.mul hs),partial_const_mul _ hs,
      add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul ((hM' (e,i) _ he).trans (le_max_right _ _)) hb.sq (sq_nonneg _)
      ((show 0 ≤ K by linarith).trans (le_max_left _ _))

private theorem R_cont (i : Axis) (j : Fin 2) : Continuous (fun ε => R ε i j) := by
  fin_cases j <;> simp [R] <;> fun_prop

private theorem R_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, Small b → ∀ i j, |R (b^2) i j| ≤ M := by
  obtain ⟨M,hM,hM'⟩ := compact_bound (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (fun p : Axis × Fin 2 => fun ε => R ε p.1 p.2) (fun p => R_cont p.1 p.2)
  exact ⟨M,hM,fun b hb i j => hM' (i,j) _ ⟨sq_nonneg _,by linarith [hb.sq,hb.le]⟩⟩

private theorem ca_bound (i : Axis) : |ca i| ≤ 1 := by
  fin_cases i <;> norm_num [ca]

private theorem dquartic (t : ℝ) : deriv quartic t = (t^3+3*t)/6 := by
  have ht := hasDerivAt_id' t
  have h := ((((ht.pow 4).add ((ht.pow 2).const_mul (6:ℝ))).sub_const 3).div_const 24).deriv
  unfold quartic
  simp only [Pi.add_apply,Pi.pow_apply] at h
  rw [h]
  ring

private theorem quartic_smooth : ContDiff ℝ ∞ quartic := by
  unfold quartic
  fun_prop

private theorem edge_partial (ε : ℝ) (e : Face) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin 2) (z : X 2) :
    partialX i (edgeG ε g e) z =
      ca e.1 * (deriv g (crossCoord ε e z) * R ε e.1 i) - partialX i (localQuad ε e) z := by
  have hs : ContDiff ℝ ∞ (fun x => g (crossCoord ε e x)) := hg.comp (cross_smooth ε e)
  unfold edgeG
  rw [partialX_sub ((contDiff_const.mul hs).sub contDiff_const) (localQuad_smooth ε e),
    partialX_sub (contDiff_const.mul hs) contDiff_const,partialX_const,sub_zero,
    partial_const_mul _ hs,partial_comp hg (cross_smooth _ _),cross_partial]

private theorem profile_close {b C M : ℝ} (p : RodData b C) (n : ℕ) (hM : 1 ≤ M)
    (hr : ∀ i j, |R (b^2) i j| ≤ M) (e : Face) {z : X 2} (hz : z ∈ hex) (he : Near 9 b e z) :
    CloseAt b (C*M) (edgeG (b^2) (p.g n) e) (edgeG (b^2) quartic e) z := by
  have ht := cross_range p.small hz he
  have hc : 0 ≤ C := by linarith [p.one]
  constructor
  · unfold edgeG
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right, ← mul_sub,abs_mul]
    calc
      _ ≤ 1*(C*b^2) := mul_le_mul (ca_bound _) (p.appr n _ ht) (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hM) (sq_nonneg _)
  · intro i
    rw [edge_partial _ _ (p.gs n),edge_partial _ _ quartic_smooth,
      sub_sub_sub_cancel_right, ← mul_sub, ← sub_mul, dquartic,abs_mul,abs_mul]
    calc
      _ ≤ 1 * (C*b*M) := mul_le_mul (ca_bound _)
        (mul_le_mul (p.slope n _ ht) (hr _ _) (abs_nonneg _) (mul_nonneg hc p.small.pos.le))
        (by positivity) zero_le_one
      _ = _ := by ring

theorem macro_hessian_bound {b : ℝ} (hb : Small b) (i j : Fin 2) (z : X 2) :
    |partialX i (partialX j (macroQuad (b^2))) z| ≤ 2 := by
  rw [macro_hessian]
  split
  · split <;> norm_num
  · rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg b),abs_of_pos sqrt3_pos]
    have h : Real.sqrt 3 ≤ 2 := by nlinarith [sqrt3_sq]
    exact (mul_le_mul (show b^2 ≤ 1 by linarith [hb.sq,hb.le]) h sqrt3_pos.le
      zero_le_one).trans_eq (one_mul _)

private theorem edge_bounded {b C M : ℝ} (p : RodData b C) (n : ℕ) (hM : 1 ≤ M)
    (hr : ∀ i j, |R (b^2) i j| ≤ M) (e : Face) (z : X 2) :
    BoundedAt (M*(C*M)+2) (edgeG (b^2) (p.g n) e) z := by
  have hc : 0 ≤ C := by linarith [p.one]
  have hm : 0 ≤ M := by linarith
  intro i j
  rw [edge_hessian _ _ (p.gs n)]
  refine (abs_sub _ _).trans (add_le_add ?_ (macro_hessian_bound p.small i j z))
  rw [abs_mul,abs_mul,abs_mul]
  exact (mul_le_mul (ca_bound _) (mul_le_mul (hr _ _)
    (mul_le_mul (p.curv n _) (hr _ _) (abs_nonneg _) hc) (by positivity) hm)
    (by positivity) zero_le_one).trans_eq (one_mul _)

theorem edge_bounds {C : ℝ} (hc : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, ∀ (p : RodData b C), ∀ n e z, z ∈ hex → Near 9 b e z →
      Joins b M (edgeG (b^2) (p.g n) e) (baseEdge e) z := by
  obtain ⟨M,hM,hM'⟩ := R_bound
  obtain ⟨K,hK,hK'⟩ := tilt_close
  have hle : 1 ≤ C*M+K := by nlinarith
  refine ⟨max (C*M+K) (M*(C*M)+2),hle.trans (le_max_left _ _),
    fun b p n e z hz he => ?_⟩
  have ht := (profile_close p n hM (hM' b p.small) e hz he).trans (hK' _ p.small e z hz)
  exact ⟨ht.mono p.small (le_max_left _ _),
    (edge_bounded p n hM (hM' b p.small) e z).mono (le_max_right _ _)⟩
end Milton.P11
