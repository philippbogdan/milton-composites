import Milton.P4.WeakCut
import Milton.P4.Matrix
import Milton.P6.Fields

/-!
Approximate a real normal by rational directions. Frequency is selected
after the approximation, so there is no Diophantine condition on the normal.
The resulting splits have exact share, and sample any one signed L¹ test.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set
open scoped Topology Classical Milton.P6

private def step (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem directions (d : Vec) (hd : d ≠ 0) :
    ∃ q : ℕ → Fin 3 → ℤ, (∀ n, q n ≠ 0) ∧
      Tendsto (fun n i => step n * (q n i : ℝ)) atTop (𝓝 d) := by
  let a : ℕ → Fin 3 → ℤ := fun n i => ⌊d i / step n⌋
  have h : Tendsto (fun n i => step n * (a n i : ℝ)) atTop (𝓝 d) := by
    rw [tendsto_pi_nhds]
    intro i
    have hlo : Tendsto (fun n => d i - step n) atTop (𝓝 (d i)) := by
      simpa only [sub_zero] using step_zero.const_sub (d i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
    · intro n
      have ha := (div_lt_iff₀ (step_pos n)).mp (Int.lt_floor_add_one (d i / step n))
      change d i - step n ≤ step n * (⌊d i / step n⌋ : ℝ)
      linarith only [ha]
    · intro n
      exact (mul_comm _ _).le.trans ((le_div_iff₀ (step_pos n)).mp (Int.floor_le _))
  let q := fun n => if a n = 0 then coord 0 else a n
  refine ⟨q, fun n => by simp only [q]; split <;> first | assumption | exact coord_ne_zero _, ?_⟩
  apply h.congr'
  filter_upwards [h.eventually_ne hd] with n hn
  have hq : a n ≠ 0 := fun e => hn (by simp [e, show (fun _ : Fin 3 => (0:ℝ)) = 0 from rfl])
  simp only [q, ite_eq_right hq]

private theorem bounded_mask {S : Set T} (hS : MeasurableSet S) :
    ‖mask S‖ ≤ 1 := by
  rw [mask, norm_indicator2 hS]
  exact Real.sqrt_le_one.mpr measureReal_le_one

private theorem direction_change {d : Vec} {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 d))
    {w : ℕ → H} (hw : ∀ n, ‖w n‖ ≤ 2) (R : Vec → H →L[ℂ] W) (hc : Continuous R)
    (h : Tendsto (fun n => R (v n) (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => R d (w n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ‖R d - R (v n)‖ * 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_mul] using
      (((hc.tendsto d).comp hv).const_sub (R d)).norm.mul_const 2
  have he : Tendsto (fun n => (R d - R (v n)) (w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ht
    exact ((R d - R (v n)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _))
  simpa only [sub_apply, sub_add_cancel, add_zero] using he.add h

private def normal (d : Vec) : H →L[ℂ] W :=
  ∑ i, (d i : ℂ) • (axis i).toContinuousLinearMap

private def transverse (i j : Fin 3) (d : Vec) : H →L[ℂ] W :=
  (d i : ℂ) • (axis j).toContinuousLinearMap - (d j : ℂ) • (axis i).toContinuousLinearMap

private theorem normal_apply (d : Vec) (w : H) :
    normal d w = vecField (fun i => (d i : ℂ)) w := by
  rw [← sum_axis (vecField _ _), normal, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (map_smul (axis i) (d i : ℂ) w).symm

private theorem normal_scaled (a : ℝ) (q : Fin 3 → ℤ) :
    normal (fun i => a * (q i : ℝ)) = (a:ℂ) • polar q := by
  simp only [normal, polar, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.smul_sum, smul_smul]

private theorem transverse_scaled (a : ℝ) (q : Fin 3 → ℤ) (i j : Fin 3) :
    transverse i j (fun k => a * (q k : ℝ)) = (a:ℂ) • skew i j q := by
  simp only [transverse, skew, Complex.ofReal_mul, Complex.ofReal_intCast, smul_sub, smul_smul]

/-- An exact fractional subset and a bound for the discarded part. -/
structure Portion (S : Set T) (θ : ℝ) (C : T → ℝ) (ε : ℝ) (A : Set T) : Prop where
  part : A ⊆ S
  meas : MeasurableSet A
  mass : volume.real A = θ * volume.real S
  cost : (∫ x in S \ A, C x) ≤ (1-θ) * (∫ x in S, C x) + ε

def jumpMask (A S : Set T) (θ : ℝ) : H := mask A - (θ:ℂ) • mask S

private theorem integer_step {S : Set T} (hS : MeasurableSet S)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (C : T → ℝ) (hC : Integrable C volume)
    {ε : ℝ} (hε : 0 < ε) {q : Fin 3 → ℤ} (hq : q ≠ 0) (n : ℕ) :
    ∃ A : Set T, Portion S θ C ε A ∧
      ‖Gᗮ.starProjection (polar q (jumpMask A S θ))‖ < step n ∧
      ∀ i j, ‖G.starProjection (skew i j q (jumpMask A S θ))‖ < step n := by
  choose r _ hv using fun m => exact_width hq m hS hθ
  let w (m : ℕ) := jumpMask (slice q m S (r m)) S θ
  have good (R : WaveTest) (hR : ∀ k, R k (mode k) = 0) :
      ∀ᶠ m in atTop, ‖R q (w m)‖ < step n := by
    simpa only [w, jumpMask, dist_zero_right] using
      Metric.tendsto_nhds.mp (adjusted_oscillation R hR hq hS hθ r hv) _ (step_pos n)
  have hall : ∀ᶠ m in atTop, ∀ i j, ‖skewTest i j q (w m)‖ < step n :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      good (skewTest i j) (skewTest_mode i j)
  have hc := (adjusted_integral hq hS hθ r hv C hC).eventually_lt_const
    (lt_add_of_pos_right _ hε)
  obtain ⟨m, hm, hp, ht⟩ := (hc.and ((good polarTest polarTest_mode).and hall)).exists
  exact ⟨slice q m S (r m), ⟨inter_subset_left, measurable_slice hS _ _ _, hv m, hm.le⟩, hp, ht⟩

/-- The two tests required of a split with real normal d. -/
structure PlaneTests (d : Vec) (w : ℕ → H) : Prop where
  normal : Tendsto (fun n => Gᗮ.starProjection (vecField (fun i => (d i:ℂ)) (w n))) atTop (𝓝 0)
  tangent : ∀ i j : Fin 3, Tendsto (fun n => G.starProjection
      ((d i:ℂ) • axis j (w n) - (d j:ℂ) • axis i (w n))) atTop (𝓝 0)

/-- Choose the integer directions first, and then the frequency and width
for each direction. Neither selection depends on the field being tested. -/
theorem real_cuts {S : Set T} (hS : MeasurableSet S) (d : Vec) (hd : d ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (C : T → ℝ) (hC : Integrable C volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set T, (∀ n, Portion S θ C ε (A n)) ∧
      PlaneTests d (fun n => jumpMask (A n) S θ) := by
  obtain ⟨q,hq,hlim⟩ := directions d hd
  choose A hA hp ht using fun n => integer_step hS hθ C hC hε (hq n) n
  let w n := jumpMask (A n) S θ
  have hw (n : ℕ) : ‖w n‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ.1, show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (bounded_mask (hA n).meas)
      ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (bounded_mask hS))
  have scaled (L : ℕ → W) (hL : ∀ n, ‖L n‖ < step n) :
      Tendsto (fun n => (step n : ℂ) • L n) atTop (𝓝 0) := by
    have hl := squeeze_zero_norm (fun n => (hL n).le) step_zero
    simpa only [Function.comp_apply, smul_zero] using
      ((Complex.continuous_ofReal.tendsto 0).comp step_zero).smul hl
  refine ⟨A,hA,?_,?_⟩
  · simp only [← normal_apply]
    apply direction_change hlim hw (fun v => Gᗮ.starProjection.comp (normal v))
    · unfold normal
      fun_prop
    · simp only [ContinuousLinearMap.comp_apply, normal_scaled, smul_apply, map_smul]
      exact scaled _ hp
  · intro i j
    apply direction_change hlim hw (fun v => G.starProjection.comp (transverse i j v))
    · unfold transverse
      fun_prop
    · simp only [ContinuousLinearMap.comp_apply, transverse_scaled, smul_apply, map_smul]
      exact scaled _ (fun n => ht n i j)

end Milton.P4
