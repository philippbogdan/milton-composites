import Milton.P11.Bending

/-! The skew term (including the large block rotation) disappears on
taking the symmetric gradient. Wherever h′ = 1 the remaining strain is
exactly trace free and has h as a factor. -/

noncomputable section
namespace Milton.P11
open Milton.Elastic Milton.P8 Filter Set
open scoped ContDiff Topology InnerProductSpace

def dilation (w : X 2 → X 2) : Field 2 := fun z => eye 2 + sym (jac w z)

theorem dilation_local {w v : X 2 → X 2} {z : X 2} (h : w =ᶠ[𝓝 z] v) :
    dilation w z = dilation v z := by
  unfold dilation jac
  rw [h.fderiv_eq]

private theorem coordinate_partial (i j : Fin 2) (z : X 2) :
    partialX j (fun x => x i) z = if j = i then 1 else 0 := by
  let L : X 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : fderiv ℝ (fun x : X 2 => x i) z = L := L.hasFDerivAt.fderiv
  unfold partialX
  rw [h]
  simp [L,Pi.single_apply,eq_comm]

private theorem partialX_neg (g : X 2 → ℝ) (i : Fin 2) (z : X 2) :
    partialX i (fun x => -g x) z = -partialX i g z := by
  simp only [partialX,fderiv_fun_neg,neg_apply]

private theorem block_jac (b : ℝ) (z : X 2) (i j : Fin 2) :
    jac (blockField b) z i j =
      if i = j then -1 else if i = 0 then -whirl b else whirl b := by
  have h (k : Fin 2) : ContDiff ℝ ∞ (fun x : X 2 => x k) := by fun_prop
  rw [jac_entry ((blockField_smooth b).of_le (by simp))]
  fin_cases i
  · change partialX j (fun x => -x 0 - whirl b * x 1) z = _
    rw [partialX_sub (h 0).neg (contDiff_const.mul (h 1)),
      partialX_neg,partial_const_mul _ (h 1),coordinate_partial,coordinate_partial]
    fin_cases j <;> simp
  · change partialX j (fun x => -x 1 + whirl b * x 0) z = _
    rw [partialX_add (h 1).neg (contDiff_const.mul (h 0)),
      partialX_neg,partial_const_mul _ (h 0),coordinate_partial,coordinate_partial]
    fin_cases j <;> simp

private theorem sym_entry (M : Array₂ 2) (i j : Fin 2) :
    (sym M).val (i,j) = (M i j + M j i)/2 := rfl

theorem dilation_block (b : ℝ) (z : X 2) : dilation (blockField b) z = 0 := by
  apply plane_ext <;> simp [dilation,sym_entry,block_jac]

private theorem twist_partial (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (e : Face) (z : X 2) (hr : deriv h (crossCoord (b^2) e z) = 1) (j : Fin 2) :
    partialX j (twist b h e) z =
      deriv (ramp b) (axisCoord (b^2) e z) * B (b^2) e.1 j +
      h (crossCoord (b^2) e z)/3 * deriv (deriv (ramp b)) (axisCoord (b^2) e z) * R (b^2) e.1 j +
      (h (crossCoord (b^2) e z))^2/6 * deriv (deriv (deriv (ramp b))) (axisCoord (b^2) e z) *
        B (b^2) e.1 j := by
  have hq : ContDiff ℝ ∞ (fun x => h (crossCoord (b^2) e x)) := hh.comp (cross_smooth _ _)
  have ha : ContDiff ℝ ∞ (fun x => ramp b (axisCoord (b^2) e x)) :=
    (ramp_smooth b).comp (axis_smooth _ _)
  have hs := smooth_deriv (smooth_deriv (ramp_smooth b))
  have ht : ContDiff ℝ ∞ (fun x => deriv (deriv (ramp b)) (axisCoord (b^2) e x)) :=
    hs.comp (axis_smooth _ _)
  unfold twist
  rw [partialX_add (ha.add contDiff_const) ((contDiff_const.mul (hq.mul hq)).mul ht),
    partialX_add ha contDiff_const, partialX_const,
    partialX_mul (contDiff_const.mul (hq.mul hq)) ht,partial_const_mul _ (hq.mul hq),
    partialX_mul hq hq,partial_comp hh (cross_smooth _ _),hr,
    partial_comp (ramp_smooth b) (axis_smooth _ _),partial_comp hs (axis_smooth _ _),
    cross_partial,axis_partial]
  ring

private theorem transverse_partial (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (e : Face) (z : X 2) (hr : deriv h (crossCoord (b^2) e z) = 1) (j : Fin 2) :
    partialX j (transverse b h e) z =
      deriv (ramp b) (axisCoord (b^2) e z) * R (b^2) e.1 j +
      h (crossCoord (b^2) e z) * deriv (deriv (ramp b)) (axisCoord (b^2) e z) * B (b^2) e.1 j := by
  have hq : ContDiff ℝ ∞ (fun x => h (crossCoord (b^2) e x)) := hh.comp (cross_smooth _ _)
  have hs := smooth_deriv (ramp_smooth b)
  have ht : ContDiff ℝ ∞ (fun x => deriv (ramp b) (axisCoord (b^2) e x)) :=
    hs.comp (axis_smooth _ _)
  unfold transverse
  rw [partialX_mul hq ht,partial_comp hh (cross_smooth _ _),hr,
    partial_comp hs (axis_smooth _ _),cross_partial,axis_partial]
  ring

private theorem bend_jac (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (e : Face) (z : X 2) (i j : Fin 2) :
    jac (bend b h e) z i j = jac (blockField b) z i j +
      amp b * (R (b^2) e.1 i * partialX j (twist b h e) z -
        B (b^2) e.1 i * partialX j (transverse b h e) z) := by
  have he : (fun x => bend b h e x i) = fun x => blockField b x i +
      amp b * (R (b^2) e.1 i * twist b h e x - B (b^2) e.1 i * transverse b h e x) := by
    funext x
    simp [bend,mul_comm]
  have hB := contDiff_pi.mp (blockField_smooth b) i
  have hT := twist_smooth b hh e
  have hS := transverse_smooth b hh e
  rw [jac_entry ((bend_smooth b hh e).of_le (by simp)),he]
  change partialX j _ z = _
  rw [partialX_add hB (contDiff_const.mul ((contDiff_const.mul hT).sub (contDiff_const.mul hS))),
    partial_const_mul _ ((contDiff_const.mul hT).sub (contDiff_const.mul hS)),
    partialX_sub (contDiff_const.mul hT) (contDiff_const.mul hS),
    partial_const_mul _ hT,partial_const_mul _ hS,
    jac_entry ((blockField_smooth b).of_le (by simp))]
  rfl

private def strainTerms (l r : X 2) (p q t : ℝ) : Array₂ 2 :=
  fun i j => p * (r i * r j / 3 - l i * l j) + t*q/6 * r i * l j

private def bendFactor (b : ℝ) (e : Face) (t : ℝ) (z : X 2) : V 2 :=
  amp b • sym (strainTerms (B (b^2) e.1) (R (b^2) e.1)
    (deriv (deriv (ramp b)) (axisCoord (b^2) e z))
    (deriv (deriv (deriv (ramp b))) (axisCoord (b^2) e z)) t)

private theorem dilation_bend (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (e : Face) (z : X 2) (hr : deriv h (crossCoord (b^2) e z) = 1) :
    dilation (bend b h e) z =
      h (crossCoord (b^2) e z) • bendFactor b e (h (crossCoord (b^2) e z)) z := by
  have he : dilation (bend b h e) z = dilation (blockField b) z +
      h (crossCoord (b^2) e z) • bendFactor b e (h (crossCoord (b^2) e z)) z := by
    ext ⟨i,j⟩
    simp only [dilation,bendFactor,entry_add,entry_smul,sym_entry,bend_jac b hh,
      twist_partial b hh e z hr,transverse_partial b hh e z hr,strainTerms]
    ring
  rw [he,dilation_block,zero_add]

private theorem bendFactor_trace (b : ℝ) (e : Face) (t : ℝ) (z : X 2) :
    trace (bendFactor b e t z) = 0 := by
  let p := deriv (deriv (ramp b)) (axisCoord (b^2) e z)
  let q := deriv (deriv (deriv (ramp b))) (axisCoord (b^2) e z)
  simp only [trace,bendFactor,Fin.sum_univ_two,entry_smul,sym_entry,strainTerms]
  linear_combination (amp b * p / 3) * cross_size (b^2) e.1 +
    (amp b * t * q / 6) * ortho (b^2) e.1

private theorem factor_cont (b : ℝ) (e : Face) :
    Continuous (fun y : ℝ × X 2 => bendFactor b e y.1 y.2) := by
  let a (y : ℝ × X 2) := axisCoord (b^2) e y.2
  let p (y : ℝ × X 2) := deriv (deriv (ramp b)) (a y)
  let q (y : ℝ × X 2) := deriv (deriv (deriv (ramp b))) (a y)
  have hr := smooth_deriv (smooth_deriv (ramp_smooth b))
  have ha : Continuous a := (axis_cont (b^2) e).comp continuous_snd
  have hp : Continuous p := hr.continuous.comp ha
  have hq : Continuous q := (smooth_deriv hr).continuous.comp ha
  have hf : Continuous (fun y : ℝ × X 2 =>
      strainTerms (B (b^2) e.1) (R (b^2) e.1) (p y) (q y) y.1) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold strainTerms
    exact (hp.mul continuous_const).add
      ((((continuous_fst.mul hq).div_const _).mul continuous_const).mul continuous_const)
  exact (show Continuous (fun _ : ℝ × X 2 => amp b) from continuous_const).smul
    ((symMap 2).continuous.comp hf)

private theorem factor_bound (b : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ e z, z ∈ hex → ∀ t, |t| ≤ 1 → ‖bendFactor b e t z‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := compact_bound ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod compact_hex)
    (fun e y => ‖bendFactor b e y.1 y.2‖) (fun e => (factor_cont b e).norm)
  exact ⟨K,hK,fun e z hz t ht => (le_abs_self _).trans (h e (t,z) ⟨abs_le.mp ht,hz⟩)⟩

theorem disp_cheap {b C : ℝ} (p : RodData b C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n z, z ∈ hex → Safe b p.S z →
      trace (dilation (disp p n) z) = 0 ∧
        ‖dilation (disp p n) z‖ ≤ K * (1/((n:ℝ)+1)) := by
  obtain ⟨K,hK,h⟩ := factor_bound b
  have hk : 0 ≤ K := by linarith
  refine ⟨K,hK,fun n z hz hs => ?_⟩
  rcases disp_local p n hz hs with he | ⟨e,hr,he⟩
  · rw [dilation_local he,dilation_block,norm_zero]
    exact ⟨by simp [trace],by positivity⟩
  · let t := p.h n (crossCoord (b^2) e z)
    have ht : |t| ≤ 1/((n:ℝ)+1) := p.bound _ _
    have ht' : |t| ≤ 1 := ht.trans ((div_le_iff₀ (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [dilation_local he,dilation_bend b (p.hs n) _ _ (p.retained n _ hr)]
    constructor
    · rw [← eye_inner, tensor_inner_smul_right,eye_inner,bendFactor_trace,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul (h e z hz t ht') ht (abs_nonneg _) hk

end Milton.P11
