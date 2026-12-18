import Milton.P6.Direction
import Milton.P6.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A localized stripe pattern with zero mean is an asymptotic plane wave.
Only the two complete Fourier systems and norm estimates are needed.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter UnitAddTorus Set
open scoped Topology Classical InnerProductSpace ENNReal

/-- Uniform bounds let us check convergence on a total family. -/
theorem tendsto_zero_of_span {X Y ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : ℕ → X →L[ℂ] Y) (b : ι → X) (hb : (Submodule.span ℂ (range b)).topologicalClosure = ⊤)
    (C : ℝ) (hC : ∀ n, ‖L n‖ ≤ C) (h : ∀ i, Tendsto (fun n => L n (b i)) atTop (𝓝 0))
    (x : X) : Tendsto (fun n => L n x) atTop (𝓝 0) := by
  have hs : ∀ y ∈ Submodule.span ℂ (range b), Tendsto (fun n => L n y) atTop (𝓝 0) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add, add_zero] using hy.add hz
    | smul a y _ hy => simpa only [map_smul, smul_zero] using hy.const_smul a
  have hd : x ∈ closure (↑(Submodule.span ℂ (range b)) : Set X) := by
    rw [← Submodule.topologicalClosure_coe, hb]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := (norm_nonneg _).trans (hC 0)
  have hc' : 0 < C+1 := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hd (ε/2/(C+1)) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hs y hy) (ε/2) (by positivity)] with n hn
  refine (dist_triangle _ (L n y) _).trans_lt ?_
  have hxy' : C * dist x y < ε / 2 := by
    nlinarith only [(lt_div_iff₀ hc').mp hxy, dist_nonneg (x := x) (y := y)]
  have hbound : dist (L n x) (L n y) ≤ C * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (L n).le_of_opNorm_le (hC n) _
  linarith only [hn, hxy', hbound]

/-- R is additive in the frequency and linear in the scalar field.
The applications take the gradient error for a normal jump and the
divergence error for a tangential jump. -/
abbrev WaveTest := (Fin 3 → ℤ) →+ (H →L[ℂ] W)

variable (R : WaveTest) (hR : ∀ k, R k (mode k) = 0)

include hR in
private theorem shifted_mode (d l : Fin 3 → ℤ) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => R d (mode (l + freq d m n))) atTop (𝓝 0) := by
  have hm' : 0 < ‖(m : ℝ)‖ := norm_pos_iff.mpr (by exact_mod_cast hm)
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (n : ℝ)) 1).mpr tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm ?_ ((hN.const_mul_atTop hm').const_div_atTop ‖R l‖)
  intro n
  let k := l + freq d m n
  have ha : (m * (n + 1 : ℤ)) • (R d (mode k)) = -R l (mode k) := by
    have h : R (l + (m * (n+1 : ℤ)) • d) (mode k) = 0 := hR k
    rw [map_add, map_zsmul, add_apply, smul_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  have hb := (R l).le_opNorm (mode k)
  rw [mode_norm, mul_one, ← norm_neg, ← ha, norm_zsmul ℝ, Int.cast_mul, norm_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Real.norm_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)] at hb
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hb

include hR in
theorem modulated (d : Fin 3 → ℤ) {m : ℤ} (hm : m ≠ 0) (u : H) :
    Tendsto (fun n => R d (modulate (freq d m n) u)) atTop (𝓝 0) := by
  let L (n : ℕ) := (R d).comp (modulate (freq d m n))
  refine tendsto_zero_of_span L mode
    (span_mFourierLp_closure_eq_top (by norm_num)) ‖R d‖ ?_ ?_ u
  · intro n
    exact ((R d).opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (modulate_le _))
  · intro l
    simpa only [L, ContinuousLinearMap.comp_apply, modulate_mode] using shifted_mode R hR d l hm

private def constantCircle : Hcircle := fourierLp 2 0

private theorem constantCircle_eq : constantCircle = indicator2 (univ : Set UnitAddCircle) := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp (T := 1) 2 0,
    indicator2_ae (MeasurableSet.univ (α := UnitAddCircle))] with y hu hv
  exact hu.trans (by rw [hv, fourier_zero]; simp)

private def centered : Hcircle →L[ℂ] Hcircle :=
  ContinuousLinearMap.id ℂ Hcircle - (innerSL ℂ constantCircle).smulRight constantCircle

private theorem centered_apply (g : Hcircle) :
    centered g = g - ⟪constantCircle, g⟫_ℂ • constantCircle := rfl

private theorem centered_mode (m : ℤ) :
    centered (fourierLp 2 m) = if m = 0 then 0 else fourierLp 2 m := by
  rw [centered_apply]
  by_cases hm : m = 0
  · subst m
    have he : ⟪constantCircle, constantCircle⟫_ℂ = 1 := by
      rw [constantCircle_eq, indicator2_inner MeasurableSet.univ MeasurableSet.univ]
      simp [measureReal_def]
    change constantCircle - ⟪constantCircle, constantCircle⟫_ℂ • constantCircle =
      if (0 : ℤ) = 0 then 0 else constantCircle
    rw [he, one_smul, sub_self, ite_eq_left rfl]
  · have he : ⟪constantCircle, fourierLp 2 m⟫_ℂ = 0 := orthonormal_fourier.inner_eq_zero (Ne.symm hm)
    rw [he, zero_smul, sub_zero, ite_eq_right hm]

private theorem centered_indicator {b : Set UnitAddCircle} (hb : MeasurableSet b) :
    centered (indicator2 b) = indicator2 b - (volume.real b : ℂ) • indicator2 (univ : Set UnitAddCircle) := by
  rw [centered_apply, constantCircle_eq, indicator2_inner MeasurableSet.univ hb, univ_inter]

/-- Keep the oscillation only inside S. -/
private def window {S : Set T} (hS : MeasurableSet S) : H →L[ℂ] H :=
  weight (S.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hS)
    (by intro x; by_cases hx : x ∈ S <;> simp [hx])

private theorem window_ae {S : Set T} (hS : MeasurableSet S) (u : H) :
    ∀ᵐ x : T, window hS u x = (if x ∈ S then (1:ℂ) else 0) * u x :=
  weight_apply _ _ _ _

private theorem window_mode {S : Set T} (hS : MeasurableSet S) (k : Fin 3 → ℤ) :
    window hS (mode k) = modulate k (mask S) := by
  apply Lp.ext
  filter_upwards [window_ae hS (mode k), coeFn_mFourierLp 2 k, modulate_apply k (mask S),
    indicator2_ae hS] with x h h₁ h₂ h₃
  exact h.trans (by rw [mode, h₁, h₂, mask, h₃, mul_comm])

include hR in
private theorem localized {d : Fin 3 → ℤ} (hd : d ≠ 0) {S : Set T} (hS : MeasurableSet S)
    (g : Hcircle) :
    Tendsto (fun n => R d (window hS (pull hd n (centered g)))) atTop (𝓝 0) := by
  let L (n : ℕ) := ((R d).comp (window hS)).comp ((pull hd n).toContinuousLinearMap.comp centered)
  let C := ‖(R d).comp (window hS)‖ * ‖centered‖
  refine tendsto_zero_of_span L (fourierLp 2) (span_fourierLp_closure_eq_top (by norm_num)) C ?_ ?_ g
  · intro n
    refine (((R d).comp (window hS)).opNorm_comp_le _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖pull hd n (centered u)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact centered.le_opNorm _
  · intro m
    by_cases hm : m = 0
    · simp [L, centered_mode, hm]
    · simpa only [L, ContinuousLinearMap.comp_apply, centered_mode, ite_eq_right hm,
        LinearIsometry.coe_toContinuousLinearMap, pull_mode, window_mode]
        using modulated R hR d hm (mask S)

private theorem window_indicator {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ)
    {S : Set T} (hS : MeasurableSet S) {b : Set UnitAddCircle} (hb : MeasurableSet b) :
    window hS (pull hd n (indicator2 b)) = mask (S ∩ fast d n ⁻¹' b) := by
  apply Lp.ext
  filter_upwards [window_ae hS (pull hd n (indicator2 b)), pull_ae hd n (indicator2 b),
    (fast_preserving hd n).quasiMeasurePreserving.ae (indicator2_ae hb),
    indicator2_ae (hS.inter (hb.preimage (fast_continuous d n).measurable))] with x h h₁ h₂ h₃
  exact h.trans (by rw [h₁, h₂, mask, h₃]; by_cases hx : x ∈ S <;> simp [hx])

include hR in
/-- Refining any measurable subregion S by a fast periodic pattern b.
The mean-zero jump tends to zero in each admissible projection test. -/
theorem oscillation {d : Fin 3 → ℤ} (hd : d ≠ 0) {S : Set T} (hS : MeasurableSet S)
    {b : Set UnitAddCircle} (hb : MeasurableSet b) :
    Tendsto (fun n => R d (mask (S ∩ fast d n ⁻¹' b) - (volume.real b : ℂ) • mask S))
      atTop (𝓝 0) := by
  have h := localized R hR hd hS (indicator2 b)
  simpa only [centered_indicator hb, map_sub, map_smul,
    window_indicator hd _ hS hb, window_indicator hd _ hS MeasurableSet.univ,
    preimage_univ, inter_univ] using h

end Milton.P6
