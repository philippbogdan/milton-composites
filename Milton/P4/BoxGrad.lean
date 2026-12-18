import Milton.P4.Coordinates
import Milton.P6.Waves
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-! Integration by parts in one torus variable of a function of
the doubled box coordinates. Only opposite traces of the function
must match. Its first derivatives may have jumps at the faces. -/
noncomputable section
namespace Milton.P4.Potential

open Milton.P6 MeasureTheory Set UnitAddTorus
open scoped Milton.P6 InnerProductSpace Topology

abbrev Freq := Fin 3 → ℤ

private theorem int_lines (i : Fin 3) (f : T → ℂ) (hm : Measurable f)
    (hc : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (h : ∀ x : T, (∫ a : ℝ in (-1/2)..(-1/2 + 1), f (Function.update x i (a : UnitAddCircle))) = 0) :
    (∫ x : T, f x) = 0 := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
    change (AddCircle.haarAddCircle (T := (1 : ℝ))).IsAddHaarMeasure
    infer_instance
  let : (volume : Measure T).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle))).IsAddHaarMeasure
    infer_instance
  let g (x : T) (t : UnitAddCircle) := f (x + Pi.single i t)
  have ha : Continuous (fun t : UnitAddCircle => (Pi.single i t : T)) := by
    apply continuous_pi
    intro j
    by_cases e : j = i
    · simp [e, continuous_id']
    · simp [Pi.single_eq_of_ne e, continuous_const]
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    obtain ⟨C,hC⟩ := hc
    exact (integrable_const C).mono'
      ((hm.comp (continuous_fst.add (ha.comp continuous_snd)).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => hC _)
  have hL (x : T) : (∫ t : UnitAddCircle, g x t) = 0 := by
    have he (t : UnitAddCircle) : x + Pi.single i t = Function.update x i (x i + t) := by
      funext j
      by_cases e : j = i <;> simp [e]
    simp only [g, he]
    rw [integral_add_left_eq_self (fun a : UnitAddCircle => f (Function.update x i a)) (x i)]
    have hz := AddCircle.intervalIntegral_preimage (1:ℝ) (-1/2)
      (fun a : UnitAddCircle => f (Function.update x i a))
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hz
    exact hz.symm.trans (h x)
  have hR (t : UnitAddCircle) : (∫ x : T, g x t) = ∫ x : T, f x :=
    integral_add_right_eq_self f _
  have ht := integral_integral_swap hg
  simp only [hL, hR, integral_const, probReal_univ, one_smul] at ht
  exact ht.symm

private theorem rep_update (x : T) (i : Fin 3) (a : ℝ)
    (ha : a ∈ Ioc (-1/2 : ℝ) (-1/2+1)) :
    rep (Function.update x i (a : UnitAddCircle)) = Function.update (rep x) i a := by
  let e := measurableEquivPiIoc left
  have hb : Function.update (rep x) i a ∈ box := by
    intro j
    by_cases hji : j = i
    · simpa [hji, left] using ha
    · simpa [hji] using rep_mem x j
  let y : {v : X // ∀ j, v j ∈ Ioc (left j) (left j + 1)} := ⟨_,hb⟩
  have hy : e.symm y = Function.update x i (a : UnitAddCircle) := by
    dsimp only [e]
    rw [coe_symm_measurableEquivPiIoc_apply]
    funext j
    by_cases hji : j = i
    · simp [y, hji]
    · simp [y, hji, rep]
  rw [← hy]
  exact congrArg Subtype.val (e.apply_symm_apply y)

private theorem q_update (x : T) (i : Fin 3) (a : ℝ)
    (ha : a ∈ Ioc (-1/2 : ℝ) (-1/2+1)) :
    q (Function.update x i (a : UnitAddCircle)) = Function.update (q x) i (2*a) := by
  rw [q, rep_update x i a ha, q]
  funext j
  by_cases hji : j = i <;> simp [hji]

private theorem move_line (x : X) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun a : ℝ => Function.update x i (2*a))
      ((2 : ℝ) • (Pi.single i 1 : X)) t := by
  have he : (fun a : ℝ => Function.update x i (2*a)) =
      fun a : ℝ => Function.update x i 0 + (2*a) • (Pi.single i 1 : X) := by
    funext a j
    by_cases hj : j = i <;> simp [hj]
  rw [he]
  simpa using (((hasDerivAt_id' t).const_mul (2:ℝ)).smul_const (Pi.single i 1 : X)).const_add
    (Function.update x i 0)

private def freq (k : Freq) (i : Fin 3) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)

private theorem move_char (k : Freq) (x : T) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun a : ℝ => mFourier k (Function.update x i (a : UnitAddCircle)))
      (mFourier k (Function.update x i (t : UnitAddCircle)) * freq k i) t := by
  let C := ∏ j ∈ Finset.univ.erase i, fourier (k j) (x j)
  have he (a : ℝ) : mFourier k (Function.update x i (a : UnitAddCircle)) =
      C * Complex.exp (freq k i * (a:ℂ)) := by
    change (∏ j, fourier (k j) (Function.update x i (a : UnitAddCircle) j)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, fourier_coe_apply,
      Complex.ofReal_one, div_one]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  simp_rw [he]
  have hf := (((hasDerivAt_id' t).ofReal_comp).const_mul (freq k i)).cexp.const_mul C
  simpa only [mul_assoc, Complex.ofReal_one, mul_one] using hf

def Faces (f : X → ℝ) : Prop :=
  ∀ (x : X), x ∈ cube → ∀ i : Fin 3, x i = -1 →
    f x = f (Function.update x i 1)

private theorem line_zero (f : X → ℝ) (hf : ContDiff ℝ 1 f) (hp : Faces f)
    (i : Fin 3) (k : Freq) (x : T) :
    (∫ a : ℝ in (-1/2)..(-1/2 + 1),
      let y := Function.update x i (a : UnitAddCircle)
      mFourier k y * ((fderiv ℝ f (q y) (Pi.single i 1) : ℝ) : ℂ) * 2 +
        mFourier k y * (f (q y) : ℂ) * freq k i) = 0 := by
  let z (a : ℝ) : X := Function.update (q x) i (2*a)
  let m (a : ℝ) := mFourier k (Function.update x i (a : UnitAddCircle))
  let v := (Pi.single i 1 : X)
  let F (a : ℝ) : ℂ := m a * (f (z a) : ℂ)
  let L (a : ℝ) : ℂ := m a * (fderiv ℝ f (z a) v : ℂ) * 2 + m a * (f (z a) : ℂ) * freq k i
  have hd (a : ℝ) : HasDerivAt F (L a) a := by
    have hz : HasDerivAt z ((2:ℝ) • v) a := move_line _ _ _
    have H := (((hf.differentiable one_ne_zero) (z a)).hasFDerivAt.comp_hasDerivAt a hz).ofReal_comp
    have hm : HasDerivAt m (m a * freq k i) a := move_char k x i a
    have h := hm.mul H
    change HasDerivAt F (m a * freq k i * (f (z a) : ℂ) +
        m a * (fderiv ℝ f (z a) ((2:ℝ) • v) : ℂ)) a at h
    convert h using 1
    simp only [L, map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun a =>
    (move_line (q x) i a).continuousAt
  have hm : Continuous m := continuous_iff_continuousAt.mpr fun a =>
    (move_char k x i a).continuousAt
  have hL : Continuous L := by
    have hc := ((hf.continuous_fderiv one_ne_zero).comp hz).clm_apply (continuous_const (y := v))
    exact ((hm.mul (Complex.continuous_ofReal.comp hc)).mul continuous_const).add
      ((hm.mul (Complex.continuous_ofReal.comp (hf.continuous.comp hz))).mul continuous_const)
  have hbox : z (-1/2) ∈ cube := by
    have hb := q_mem x
    constructor <;> intro j <;> by_cases h : j = i
    · norm_num [z, h]
    · simpa [z, h] using hb.1 j
    · norm_num [z, h]
    · simpa [z, h] using hb.2 j
  have hend : F (-1/2 + 1) = F (-1/2) := by
    have ho := hp (z (-1/2)) hbox i (by norm_num [z])
    have hupdate : Function.update (z (-1/2)) i 1 = z (-1/2 + 1) := by
      norm_num [z]
    rw [hupdate] at ho
    simp only [F, m, AddCircle.coe_add_period, ho]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (a := (-1/2:ℝ)) (b := -1/2+1) (f' := L) (fun t _ => hd t) (hL.intervalIntegrable _ _)
  rw [hend, sub_self] at he
  rw [← he, intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ -1/2+1),
    intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ -1/2+1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a ha
  simp only [q_update x i a ha, L, z, m, v]

private theorem weighted_bound (k : Freq) {f : X → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x, ‖mFourier k x * (f (q x) : ℂ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (show IsCompact cube from isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [norm_mul, Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (((mFourier k).norm_coe_le_norm x).trans_eq
    mFourier_norm)).trans (hC _ (q_mem x))

private theorem weighted_measurable (k : Freq) {f : X → ℝ} (hf : Continuous f) :
    Measurable (fun x => mFourier k x * (f (q x) : ℂ)) :=
  (mFourier k).continuous.measurable.mul (Complex.continuous_ofReal.measurable.comp
    (hf.measurable.comp q_measurable))

private theorem weighted_integrable (k : Freq) {f : X → ℝ} (hf : Continuous f) :
    Integrable (fun x => mFourier k x * (f (q x) : ℂ)) := by
  obtain ⟨C,hC⟩ := weighted_bound k hf
  exact (integrable_const C).mono' (weighted_measurable k hf).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-- Fourier symbol of a coordinate derivative on the box of side two. -/
theorem box_partial (f : X → ℝ) (hf : ContDiff ℝ 1 f) (hp : Faces f)
    (k : Freq) (i : Fin 3) :
    (∫ x : T, mFourier (-k) x * (fderiv ℝ f (q x) (Pi.single i 1) : ℂ)) =
      (k i : ℂ) * ((Real.pi : ℂ) * Complex.I * ∫ x : T, mFourier (-k) x * (f (q x) : ℂ)) := by
  let g := fun y => fderiv ℝ f y (Pi.single i 1)
  have hg : Continuous g := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let F := fun x => mFourier (-k) x * (f (q x) : ℂ)
  let D := fun x => mFourier (-k) x * (g (q x) : ℂ)
  have hF : Integrable F := weighted_integrable (-k) hf.continuous
  have hD : Integrable D := weighted_integrable (-k) hg
  have hb : ∃ C : ℝ, ∀ x, ‖D x * 2 + F x * freq (-k) i‖ ≤ C := by
    obtain ⟨A,hA⟩ := weighted_bound (-k) hf.continuous
    obtain ⟨B,hB⟩ := weighted_bound (-k) hg
    refine ⟨B * ‖(2:ℂ)‖ + A * ‖freq (-k) i‖, fun x => ?_⟩
    apply (norm_add_le _ _).trans
    rw [norm_mul (D x) 2, norm_mul (F x) (freq (-k) i)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))
  have h := int_lines i (fun x => D x * 2 + F x * freq (-k) i)
    (((weighted_measurable (-k) hg).mul measurable_const).add
      ((weighted_measurable (-k) hf.continuous).mul measurable_const)) hb
    (line_zero f hf hp i (-k))
  rw [integral_add (hD.mul_const 2) (hF.mul_const _),
    integral_mul_const, integral_mul_const] at h
  change (∫ x, D x) = (k i : ℂ) * ((Real.pi : ℂ) * Complex.I * ∫ x, F x)
  simp only [freq, Pi.neg_apply, Int.cast_neg] at h
  linear_combination (1/2:ℂ) * h

end Milton.P4.Potential
