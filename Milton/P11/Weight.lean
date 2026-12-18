import Milton.P11.Blend

/-! Uniform estimates for the derivatives of the strip cutoffs. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

theorem transition_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
      |deriv Real.smoothTransition t| ≤ K ∧
      |deriv (deriv Real.smoothTransition) t| ≤ K := by
  have h := smooth_deriv Real.smoothTransition.contDiff
  have h' := smooth_deriv h
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h'.continuous.continuousOn
  let K := max 1 (max A B)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,hk,fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(hA t ht).trans ((le_max_left A B).trans (le_max_right _ _)),
      (hB t ht).trans ((le_max_right A B).trans (le_max_right _ _))⟩
  have he : ∃ k : ℝ, Real.smoothTransition =ᶠ[𝓝 t] fun _ => k := by
    rcases lt_or_ge t 0 with hl|hl
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds hl] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    · have hr : 1 < t := lt_of_not_ge fun hlt => ht ⟨hl,hlt⟩
      refine ⟨1,?_⟩
      filter_upwards [lt_mem_nhds hr] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
  obtain ⟨k,hk'⟩ := he
  have hz : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hk'.deriv] with x hx
    rw [hx,deriv_const]
  simp only [hz.self_of_nhds,hz.deriv_eq,deriv_const,abs_zero]
  exact ⟨by linarith,by linarith⟩

theorem normal_bound (i : Axis) (j : Fin 2) : |normal i j| ≤ 1 := by
  have hs : (normal i 0)^2 + (normal i 1)^2 = 1 := by
    simp [normal,mul_pow,unit_axis]
  rw [abs_le]
  fin_cases j
  · change -(1:ℝ) ≤ normal i 0 ∧ normal i 0 ≤ 1
    constructor <;> nlinarith [sq_nonneg (normal i 1)]
  · change -(1:ℝ) ≤ normal i 1 ∧ normal i 1 ≤ 1
    constructor <;> nlinarith [sq_nonneg (normal i 0)]

theorem distFace_partial (e : Face) (i : Fin 2) (x : X 2) :
    partialX i (distFace e) x = dir e.2 * normal e.1 i := by
  unfold distFace
  rw [partialX_sub (contDiff_const.mul (u_smooth _)) contDiff_const, partialX_const,
    sub_zero,partial_const_mul _ (u_smooth _), u_partial]

def ScalarBounds (w : X 2 → ℝ) (b K : ℝ) (x : X 2) : Prop :=
  |w x| ≤ 1 ∧ (∀ i, |partialX i w x| * b ≤ K) ∧
    ∀ i j, |partialX i (partialX j w) x| * b^2 ≤ K

theorem fade_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : ℝ), Small b → ∀ (w : ℝ) (e : Face) (x : X 2),
      ScalarBounds (fade w b e) b K x := by
  obtain ⟨K,hK,hθ⟩ := transition_bounds
  refine ⟨K,hK,fun b hb w e x => ?_⟩
  let r := fun y => (distFace e y + w*b)/b
  let a (i : Fin 2) := dir e.2 * normal e.1 i
  have ha (i) : |a i| ≤ 1 := by
    simp only [a,abs_mul,abs_dir,one_mul,normal_bound]
  have hs : ContDiff ℝ ∞ r :=
    ((distFace_smooth e).add contDiff_const).div_const b
  have hr (i z) : partialX i r z = a i / b := by
    have he : r = fun t => b⁻¹ * (distFace e t + w*b) := by
      funext t
      unfold r; rw [div_eq_inv_mul]
    rw [he, partial_const_mul _ ((distFace_smooth e).add contDiff_const),
      partialX_add (distFace_smooth e) contDiff_const,partialX_const,distFace_partial,
      add_zero, div_eq_inv_mul]
  have h₁ (j) : partialX j (fade w b e) =
      fun y => (a j/b)*deriv Real.smoothTransition (r y) := by
    funext y
    change partialX j (fun t => Real.smoothTransition (r t)) y = _
    rw [partial_comp Real.smoothTransition.contDiff hs,hr,mul_comm]
  refine ⟨?_,?_,?_⟩
  · exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
      (Real.smoothTransition.le_one _)
  · intro i
    rw [h₁,abs_mul,abs_div,abs_of_pos hb.pos]
    calc
      _ = |a i| * |deriv Real.smoothTransition (r x)| := by
        have := hb.pos
        field_simp
      _ ≤ 1*K := mul_le_mul (ha i) (hθ _).1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro i j
    have ht := smooth_deriv Real.smoothTransition.contDiff
    have hh : ContDiff ℝ ∞ (fun y => deriv Real.smoothTransition (r y)) := ht.comp hs
    rw [h₁,partial_const_mul _ hh,partial_comp ht hs,hr,
      abs_mul,abs_mul,abs_div,abs_div,abs_of_pos hb.pos]
    calc
      _ = |a j| * |a i| * |deriv (deriv Real.smoothTransition) (r x)| := by
        have := hb.pos
        field_simp
      _ ≤ (1*1)*K := mul_le_mul (mul_le_mul (ha j) (ha i) (abs_nonneg _) zero_le_one)
        (hθ _).2 (abs_nonneg _) (by norm_num)
      _ = _ := by ring

end Milton.P11
