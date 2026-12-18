import Milton.P9.BarScale
import Milton.P9.BarMeasure

/-! Uniform control of the transformed stress and fixed-bar control
of the bending cost. No uniform bound on the inverse bending change
is needed for the limiting contact set. -/

noncomputable section
namespace Milton.P9.Bar
open Milton.Elastic Milton.Bounds Milton.P8 MeasureTheory Set Filter
open scoped Matrix InnerProductSpace ContDiff

variable {d : ℕ}

private theorem continuous_action (i : Fin d) :
    Continuous (fun b : X d => pullCLM (shearEntry i b)ᵀ) := by
  let A := fun b : X d => pullCLM (shearEntry i b)ᵀ
  have he (j k : Fin d) : Continuous (fun b : X d => (shearEntry i b)ᵀ j k) := by
    by_cases h : j = i
    · simpa only [shearEntry,Matrix.transpose_apply,Matrix.of_apply,ite_eq_left h] using
        (continuous_apply k : Continuous (fun b : X d => b k))
    · simp only [shearEntry,Matrix.transpose_apply,Matrix.of_apply,ite_eq_right h]
      exact continuous_const
  have ha (F : V d) : Continuous (fun b => A b F) := by
    let g := fun b : X d => fun j k =>
      ∑ l, ∑ m, (shearEntry i b)ᵀ l j * F.val (l,m) * (shearEntry i b)ᵀ m k
    have hg : Continuous g := continuous_pi fun j => continuous_pi fun k =>
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
        ((he l j).mul continuous_const).mul (he m k)
    exact (symMap d).continuous.comp hg
  -- As for continuous tensor families in P13.Crystal, use a fixed
  -- basis to convert evaluation continuity into norm continuity.
  let B := Module.finBasis ℝ (V d)
  let L : (Fin (Module.finrank ℝ (V d)) → V d) ≃ₗ[ℝ] Tensor d :=
    (B.constr ℝ).trans LinearMap.toContinuousLinearMap
  have hc : Continuous (fun b => L (fun j => A b (B j))) :=
    L.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun j => ha _)
  have hf : (fun b => L (fun j => A b (B j))) = A := by
    funext b
    change LinearMap.toContinuousLinearMap (B.constr ℝ fun j => (A b).toLinearMap (B j)) = A b
    rw [B.constr_self]
    rfl
  rw [hf] at hc
  exact hc

private theorem family_bound {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] (b : ℝ)
    (f : Fin d → X d → Y) (hc : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖v‖ ≤ b → ‖f i v‖ ≤ C := by
  have h (i : Fin d) : ∃ C : ℝ, ∀ v ∈ Metric.closedBall (0 : X d) b, ‖f i v‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc i).continuousOn
  choose C hC using h
  refine ⟨∑ i, |C i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro i v hv
  have hv' : v ∈ Metric.closedBall (0 : X d) b := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  apply (hC i v hv').trans
  exact (le_abs_self (C i)).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

theorem action_bound (d : ℕ) (b : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ q : Bar d, ‖q.b‖ ≤ b → ‖q.act‖ ≤ N := by
  obtain ⟨N,hN,h⟩ := family_bound (d := d) (Y := Tensor d) b
    (fun i v => pullCLM (shearEntry i v)ᵀ) continuous_action
  refine ⟨N,hN,?_⟩
  intro q
  rw [act,forward]
  exact h q.i q.b


theorem action_integral (q : Bar d) (σ : Field d) (hc : Continuous σ)
    (hs : HasCompactSupport σ) :
    (∫ x, ‖q.act (σ (q.coord x))‖^2) ≤
      q.factor * (‖q.act‖^2 * ∫ z, ‖σ z‖^2) := by
  have hs' : HasCompactSupport (fun z => ‖σ z‖^2) := by
    apply IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    exact fun hz => hx (by simp [hz])
  have hi := (hc.norm.pow 2).integrable_of_hasCompactSupport (μ := volume) hs'
  rw [q.integral_point (fun x => ‖q.act (σ (q.coord x))‖^2)]
  apply mul_le_mul_of_nonneg_left _ q.factor_pos.le
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [q.coord_point]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (q.act.le_opNorm (σ x)) 2

theorem act_bounds (d : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Bar d, ‖q.b‖ ≤ b → ‖q.act‖ ≤ C ∧
      ∀ σ : Field d, Continuous σ → HasCompactSupport σ →
       (∫ x, ‖q.act (σ (q.coord x))‖^2) ≤ C * q.r^d * (∫ x, ‖σ x‖^2) := by
  obtain ⟨M,hm,hm'⟩ := shear_volume_bound d b
  obtain ⟨N,hn,hn'⟩ := action_bound d b
  let C := 1 + N + M*N^2
  have hc : 0 < C := by unfold C; positivity
  have hnC : N ≤ C := by unfold C; linarith only [mul_nonneg hm (sq_nonneg N)]
  have hmC : M*N^2 ≤ C := by unfold C; linarith only [hn]
  refine ⟨C,hc,fun q hq => ⟨(hn' q hq).trans hnC,fun σ hσ hs => ?_⟩⟩
  have hb := mul_le_mul (hm' q hq) (pow_le_pow_left₀ (norm_nonneg q.act) (hn' q hq) 2)
    (sq_nonneg _) hm
  apply (q.action_integral σ hσ hs).trans
  rw [← mul_assoc, factor, mul_assoc (q.r^d), mul_comm C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb.trans hmC) (pow_nonneg q.pos.le _))
    (integral_nonneg fun _ => sq_nonneg _)

theorem spin_bounds (q : Bar d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X d → X d, ContDiff ℝ ∞ u →
      (∀ z, ‖sym (jac (fun x => q.spin.symm (u (q.coord x))) (q.point z))‖ ≤
        C * ‖sym (jac u z)‖) ∧
      ∀ J : Set (X d), IsCompact J →
       (∫ x in q.point '' J, ‖sym (jac (fun x => q.spin.symm (u (q.coord x))) x)‖^2) ≤
        C * (∫ z in J, ‖sym (jac u z)‖^2) := by
  let M := q.r⁻¹ * ‖pullCLM q.backward‖
  let C := 1 + M + q.factor*M^2
  have hr := q.pos
  have hf := q.factor_pos
  have hm : 0 ≤ M := by unfold M; positivity
  have hc : 0 < C := by unfold C; positivity
  have hmC : M ≤ C := by unfold C; linarith only [mul_nonneg hf.le (sq_nonneg M)]
  have hfC : q.factor*M^2 ≤ C := by unfold C; linarith only [hm]
  refine ⟨C,hc,fun u hu => ?_⟩
  let f := fun x => sym (jac (fun x => q.spin.symm (u (q.coord x))) x)
  let g := fun z => sym (jac u z)
  have hb (z : X d) : ‖f (q.point z)‖ ≤ M * ‖g z‖ := by
    unfold f g M
    rw [q.spin_strain hu,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pull_norm _ _) (inv_pos.mpr hr).le
  refine ⟨fun z => (hb z).trans (mul_le_mul_of_nonneg_right hmC (norm_nonneg _)),?_⟩
  intro J hJ
  have hg : Continuous g := (symMap d).continuous.comp (continuous_jac (hu.of_le (by simp)))
  have hi : IntegrableOn (fun z => ‖g z‖^2) J :=
    (hg.norm.pow 2).continuousOn.integrableOn_compact hJ
  calc
    _ = q.factor * ∫ z in J, ‖f (q.point z)‖^2 := q.setIntegral_point J _
    _ ≤ q.factor * (M^2 * ∫ z in J, ‖g z‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hf.le
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hi.const_mul _) (Eventually.of_forall fun x => ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfC (integral_nonneg fun _ => sq_nonneg _)

end Milton.P9.Bar
