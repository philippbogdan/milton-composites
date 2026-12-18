import Milton.P4.PlaneCut
import Milton.P4.Eigen
import Milton.P6.Cell

/-!
A coating inside a prescribed measurable parent. The cuts are taken in
the positive eigendirections of P. Their final discarded masses are
the corresponding eigenvalues multiplied by ξ, relative to the parent.
The comparison field vanishes off the parent and has the required
constant matrix on the retained part.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set Matrix
open scoped Topology Classical Milton.P6

private structure Coated (S A : Set T) (X U : Mat) (f : ℝ)
    (C : T → ℝ) (ε : ℝ) : Prop where
  portion : Portion S f C ε A
  small : ∀ i : Fin 3,
    ‖G.starProjection (vecField (fun j => (U j i:ℂ)) (jumpMask A S f))‖ < ε
  columns : ∀ i : Fin 3, ∃ Z : W,
    ‖G.starProjection (axis i (jumpMask A S f)) - Z‖ < ε ∧
    (∀ j, ∀ᵐ x : T, x ∉ S → Z j x = 0) ∧
    ∀ j, ∀ᵐ x : T, x ∈ A → Z j x = (X j i:ℂ)

variable {S B A : Set T} {C : T → ℝ} {ε θ g : ℝ} {U X Y : Mat}

private theorem trivial_coating (hS : MeasurableSet S) (U : Mat) (C : T → ℝ) (hε : 0 < ε) :
    Coated S S 0 U 1 C ε := by
  refine ⟨⟨Subset.rfl, hS, by simp, by simp [hε.le]⟩, ?_, ?_⟩
  · intro i
    have hzero : vecField (fun j => (U j i:ℂ)) (jumpMask S S 1) = 0 := by
      apply PiLp.ext
      intro j
      simp [vecField, jumpMask]
    simpa only [hzero, map_zero, norm_zero] using hε
  · intro i
    refine ⟨0, by simp [jumpMask, hε], ?_, ?_⟩
    · intro j
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure T)] with x hx _
      exact hx
    · intro j
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure T)] with x hx _
      simp

private theorem field_value (hS : MeasurableSet S) (hB : MeasurableSet B)
    (d : Vec) (i j : Fin 3) :
    ∀ᵐ x : T, ((d i:ℂ) • vecField (fun k => (d k:ℂ)) (jumpMask B S θ) : W) j x =
      (d i:ℂ) * d j * ((if x ∈ B then 1 else 0) - (θ:ℂ) * (if x ∈ S then 1 else 0)) := by
  let w := jumpMask B S θ
  change ∀ᵐ x : T, ((d i:ℂ) • (d j:ℂ) • w) x = _
  filter_upwards [Lp.coeFn_smul (d i:ℂ) ((d j:ℂ) • w), Lp.coeFn_smul (d j:ℂ) w,
    Lp.coeFn_sub (mask B) ((θ:ℂ) • mask S), Lp.coeFn_smul (θ:ℂ) (mask S),
    indicator2_ae hB, indicator2_ae hS] with x ha hb hc he hf hg
  rw [ha, Pi.smul_apply, hb, Pi.smul_apply]
  unfold w jumpMask
  rw [hc, Pi.sub_apply, he, Pi.smul_apply, mask, mask, hf, hg, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

private theorem one_coating (hS : MeasurableSet S) {d : Vec} (hd : d ⬝ᵥ d = 1)
    (hU : d ᵥ* U = 0) (hθ : θ ∈ Icc (0:ℝ) 1) (hC : Integrable C volume) (hε : 0 < ε) :
    ∃ B, Coated S B ((1-θ) • vecMulVec d d) U θ C ε := by
  have hn : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨B,hB,h⟩ := real_cuts hS d hn hθ C hC hε
  have ht : ∀ᶠ n in atTop, ∀ i : Fin 3, ‖G.starProjection
      (vecField (fun j => (U j i:ℂ)) (jumpMask (B n) S θ))‖ < ε := by
    refine eventually_all.mpr fun i => ?_
    have ha := h.parallel (v := fun j => U j i) hn (congrFun hU i)
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp ha ε hε
  have hp := eventually_all.mpr fun i => Metric.tendsto_nhds.mp (h.column hd i) ε hε
  obtain ⟨n, hs, hc⟩ := (ht.and hp).exists
  refine ⟨B n, hB n, hs, fun i => ⟨(d i:ℂ) •
    vecField (fun j => (d j:ℂ)) (jumpMask (B n) S θ), ?_, ?_, ?_⟩⟩
  · simpa only [dist_zero_right] using hc i
  · intro j
    filter_upwards [field_value (θ := θ) hS (hB n).meas d i j] with x hx hxS
    have hxB : x ∉ B n := fun h => hxS ((hB n).part h)
    rw [hx]
    simp [hxB, hxS]
  · intro j
    filter_upwards [field_value (θ := θ) hS (hB n).meas d i j] with x hx hxB
    have hxS := (hB n).part hxB
    simp only [hx, ite_eq_left hxS, ite_eq_left hxB, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

private theorem jump_comp :
    jumpMask A S (g*θ) = jumpMask A B g + (g:ℂ) • jumpMask B S θ := by
  unfold jumpMask
  rw [Complex.ofReal_mul, smul_sub, smul_smul]
  abel

private theorem portion_comp (h : Portion S θ C ε B) (k : Portion B g C ε A)
    (hC : Integrable C volume) (hg : g ∈ Icc (0:ℝ) 1) (hε : 0 < ε) :
    Portion S (g*θ) C (ε+ε) A := by
  have hs := k.part.trans h.part
  refine ⟨hs, k.meas, by rw [k.mass, h.mass, mul_assoc], ?_⟩
  have hc := h.cost
  have kc := k.cost
  rw [setIntegral_sdiff h.meas hC.integrableOn h.part] at hc
  rw [setIntegral_sdiff k.meas hC.integrableOn k.part] at kc
  rw [setIntegral_sdiff k.meas hC.integrableOn hs]
  linarith only [kc, mul_le_mul_of_nonneg_left hc hg.1, mul_le_mul_of_nonneg_right hg.2 hε.le]

private theorem add_error {x y : W} (hg : g ∈ Icc (0:ℝ) 1)
    (hx : ‖x‖ < ε) (hy : ‖y‖ < ε) : ‖x + (g:ℂ) • y‖ < ε + ε := by
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.1]
  exact add_lt_add hx ((mul_le_of_le_one_left (norm_nonneg _) hg.2).trans_lt hy)

private theorem field_comp (v : Vec3) (w w' : H) (a : ℂ) :
    vecField v (w + a • w') = vecField v w + a • vecField v w' := by
  apply PiLp.ext
  intro i
  change v i • (w + a • w') = v i • w + a • v i • w'
  rw [smul_add, smul_comm (v i) a]

private theorem coat_comp (h : Coated S B X U θ C ε) (k : Coated B A Y U g C ε)
    (hC : Integrable C volume) (hg : g ∈ Icc (0:ℝ) 1) (hε : 0 < ε) :
    Coated S A (Y + g • X) U (g*θ) C (ε+ε) := by
  refine ⟨portion_comp h.portion k.portion hC hg hε, ?_, ?_⟩
  · intro i
    rw [jump_comp (B := B), field_comp, map_add, map_smul]
    exact add_error hg (k.small i) (h.small i)
  · intro i
    obtain ⟨Z,he,ho,hv⟩ := h.columns i
    obtain ⟨Z',ke,ko,kv⟩ := k.columns i
    refine ⟨Z' + (g:ℂ) • Z, ?_, ?_, ?_⟩
    · rw [jump_comp (B := B), map_add, map_smul, map_add, map_smul,
        add_sub_add_comm, ← smul_sub]
      exact add_error hg ke he
    · intro j
      filter_upwards [ho j, ko j, Lp.coeFn_add (Z' j) ((g:ℂ) • Z j),
        Lp.coeFn_smul (g:ℂ) (Z j)] with x hx kx ha hm hxS
      have hxB : x ∉ B := fun hx => hxS (h.portion.part hx)
      simp only [PiLp.add_apply, PiLp.smul_apply, ha, Pi.add_apply, hm, Pi.smul_apply,
        kx hxB, hx hxS, smul_zero, add_zero]
    · intro j
      filter_upwards [hv j, kv j, Lp.coeFn_add (Z' j) ((g:ℂ) • Z j),
        Lp.coeFn_smul (g:ℂ) (Z j)] with x hx kx ha hm hxA
      simp only [PiLp.add_apply, PiLp.smul_apply, ha, Pi.add_apply, hm, Pi.smul_apply,
        kx hxA, hx (k.portion.part hxA), Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]

/-- For a new outer cut, let g be the fraction retained after all inner
cuts. The outer cut then contributes g(1-θ) to the total loss. -/
private theorem coat_chain (hS : MeasurableSet S) (hC : Integrable C volume)
    (hε : 0 < ε) (l : Vec) (d : Fin 3 → Vec) (hl : ∀ i, 0 ≤ l i)
    (hd : ∀ i, d i ⬝ᵥ d i = 1) (hU : ∀ i, l i ≠ 0 → d i ᵥ* U = 0)
    (I : Finset (Fin 3)) (hf : 0 < 1 - ∑ i ∈ I, l i) :
    ∃ A, Coated S A (∑ i ∈ I, l i • vecMulVec (d i) (d i)) U
      (1 - ∑ i ∈ I, l i) C ε := by
  induction I using Finset.induction_on generalizing S ε with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    exact ⟨S, trivial_coating hS U C hε⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi] at hf ⊢
    let g := 1 - ∑ j ∈ I, l j
    have hg : 0 < g := by unfold g; linarith only [hf, hl i]
    have hg' : g ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun j _ => hl j)
    by_cases he : l i = 0
    · simp only [he, zero_smul, zero_add]
      exact ih hS hε hg
    let θ := (g - l i) / g
    have hθ : θ ∈ Icc (0:ℝ) 1 := by
      have hpos : 0 < g - l i := by unfold g; linarith only [hf]
      exact ⟨(div_pos hpos hg).le, (div_le_one hg).mpr (sub_le_self _ (hl i))⟩
    have hmass : g * θ = 1 - (l i + ∑ j ∈ I, l j) := by
      rw [show g * θ = g - l i from mul_div_cancel₀ _ hg.ne']
      unfold g
      ring
    have hscale : g * (1-θ) = l i := by
      rw [mul_sub, mul_one, hmass]
      unfold g
      ring
    obtain ⟨B,hB⟩ := one_coating hS (hd i) (hU i he) hθ hC (half_pos hε)
    obtain ⟨A,hA⟩ := ih hB.portion.meas (half_pos hε) hg
    have h := coat_comp hB hA hC ⟨hg.le,hg'⟩ (half_pos hε)
    change Coated S A (_ + g • _) U (g * θ) C _ at h
    rw [smul_smul, hscale, add_comm _ (l i • _), hmass, add_halves] at h
    exact ⟨A,h⟩

/-- A local coating with prescribed parent fraction and weighted loss.
The tangential columns and all three comparison columns use the same set. -/
theorem coating {S : Set T} (hS : MeasurableSet S) (P U : Mat) (hP : P.PosSemidef)
    (hPU : P*U=0) (ξ : ℝ) (hξ : 0<ξ) (hf : 0 < 1-ξ*P.trace)
    (C : T → ℝ) (hC : Integrable C volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ⊆ S, MeasurableSet A ∧ volume.real A = (1-ξ*P.trace) * volume.real S ∧
      (∫ x in S \ A, C x) ≤ ξ*P.trace*(∫ x in S, C x) + ε ∧
      ∀ i : Fin 3, let w := mask A - ((1-ξ*P.trace:ℝ):ℂ) • mask S
        ‖G.starProjection (vecField (fun j => (U j i:ℂ)) w)‖ < ε ∧
        ∃ Z : W, ‖G.starProjection (axis i w) - Z‖ < ε ∧
          (∀ j, ∀ᵐ x : T, x ∉ S → Z j x = 0) ∧
          ∀ j, ∀ᵐ x : T, x ∈ A → Z j x = ((ξ * P j i:ℝ):ℂ) := by
  obtain ⟨l,d,hl,hd,hU,hres⟩ := coating_spectral hP hPU
  have tr : (∑ i, ξ * l i) = ξ * P.trace := by
    rw [hres, Matrix.trace_sum, Finset.mul_sum]
    simp only [Matrix.trace_smul, Matrix.trace_vecMulVec, hd, smul_eq_mul, mul_one]
  have he : (∑ i, (ξ * l i) • vecMulVec (d i) (d i)) = ξ • P := by
    rw [hres, Finset.smul_sum]
    simp only [smul_smul]
  obtain ⟨A,hA⟩ := coat_chain hS hC hε (fun i => ξ * l i) d
    (fun i => mul_nonneg hξ.le (hl i)) hd
    (fun i hi => hU i (right_ne_zero_of_mul hi)) Finset.univ (tr.symm ▸ hf)
  rw [tr, he] at hA
  refine ⟨A,hA.portion.part,hA.portion.meas,hA.portion.mass,?_,fun i => ⟨hA.small i,hA.columns i⟩⟩
  simpa only [sub_sub_cancel] using hA.portion.cost

end Milton.P4
