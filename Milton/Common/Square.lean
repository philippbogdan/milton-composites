import Milton.Defs.TransportCell
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two independent cuts and the associated column and row averages.
All L² spaces and integrals below use probability Haar measure.
-/
noncomputable section
namespace Milton.Square
open Milton.Transport MeasureTheory Set
open scoped Milton.Transport Classical

abbrev s := Transport.square

def cut (a : ℝ) : Set UnitAddCircle :=
  {x | (AddCircle.equivIco (1 : ℝ) 0 x).val < a}

def bit (a : ℝ) : UnitAddCircle → ℝ := (cut a).indicator (fun _ => 1)

theorem measurable_cut (a : ℝ) : MeasurableSet (cut a) :=
  measurableSet_lt
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
    measurable_const

theorem integral_bit {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ x, bit a x) = a := by
  have h : (∫ x, bit a x) = ∫ x in Ico (0:ℝ) (0+1), bit a x := by
    rw [integral_Ico_eq_integral_Ioc]
    have e := (AddCircle.integral_preimage 1 0 (bit a)).symm
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at e
    exact e
  rw [h]
  calc
    _ = ∫ x in Ico (0 : ℝ) (0+1), (Ico 0 a).indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      simp only [bit, cut, Set.indicator, Set.mem_ofPred_eq,
        AddCircle.equivIco_coe_of_mem hx, mem_Ico, hx.1, true_and]
    _ = a := by
      rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, max_self, zero_add,
        min_eq_right ha', setIntegral_const, Real.volume_real_Ico, sub_zero, max_eq_left ha]
      simp

theorem integral_pair {L : Type} [RCLike L] (u w : UnitAddCircle → L) :
    (∫ x : T 2, u (x 0)*w (x 1)) = (∫ x, u x) * (∫ x, w x) := by
  have h := measurePreserving_finTwoArrow (volume : Measure UnitAddCircle)
  exact (h.integral_comp' (fun x => u x.1 * w x.2)).trans (integral_prod_mul u w)

def col : Set (T 2) := (fun x => x 0) ⁻¹' cut (2/5)
def row : Set (T 2) := (fun x => x 1) ⁻¹' cut (1/5)

theorem measurable_col : MeasurableSet col :=
  (measurable_cut _).preimage (measurable_pi_apply _)

theorem measurable_row : MeasurableSet row :=
  (measurable_cut _).preimage (measurable_pi_apply _)

theorem mem_s (x : T 2) : x ∈ s ↔ (x ∈ col) ≠ (x ∈ row) := Iff.rfl

theorem measurable_s : MeasurableSet s := by
  have h : s = (col \ row) ∪ (row \ col) := by
    ext x
    rw [mem_s, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff]
    by_cases hx : x ∈ col <;> by_cases hy : x ∈ row <;> simp [hx,hy]
  rw [h]
  exact (measurable_col.diff measurable_row).union (measurable_row.diff measurable_col)

def U : H 2 := indicatorConstLp 2 measurable_col (measure_ne_top _ _) 1
def W : H 2 := indicatorConstLp 2 measurable_row (measure_ne_top _ _) 1
def chi : H 2 := indicatorConstLp 2 measurable_s (measure_ne_top _ _) 1

def A : H 2 := ((3:ℝ)/5) • (U - Lp.const 2 volume ((2:ℝ)/5))
def B : H 2 := ((1:ℝ)/5) • (W - Lp.const 2 volume ((1:ℝ)/5))

theorem coe_U : ∀ᵐ x : T 2, U x = bit (2/5) (x 0) :=
  indicatorConstLp_coeFn (hs := measurable_col) (hμs := measure_ne_top _ _)

theorem coe_W : ∀ᵐ x : T 2, W x = bit (1/5) (x 1) :=
  indicatorConstLp_coeFn (hs := measurable_row) (hμs := measure_ne_top _ _)

theorem coe_chi : ∀ᵐ x : T 2, chi x = if x ∈ s then 1 else 0 :=
  indicatorConstLp_coeFn (hs := measurable_s) (hμs := measure_ne_top _ _)

theorem coe_A : ∀ᵐ x : T 2, A x = 3/5 * (U x - 2/5) := by
  unfold A
  filter_upwards [Lp.coeFn_smul ((3:ℝ)/5) (U - Lp.const 2 volume ((2:ℝ)/5)),
    Lp.coeFn_sub U (Lp.const 2 volume ((2:ℝ)/5)), Lp.coeFn_const 2 (volume : Measure (T 2))
      ((2:ℝ)/5)] with x hx hy hz
  simp only [Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul] at *
  rw [hx, hy, hz]

theorem coe_B : ∀ᵐ x : T 2, B x = 1/5 * (W x - 1/5) := by
  unfold B
  filter_upwards [Lp.coeFn_smul ((1:ℝ)/5) (W - Lp.const 2 volume ((1:ℝ)/5)),
    Lp.coeFn_sub W (Lp.const 2 volume ((1:ℝ)/5)), Lp.coeFn_const 2 (volume : Measure (T 2))
      ((1:ℝ)/5)] with x hx hy hz
  simp only [Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul] at *
  rw [hx, hy, hz]

theorem ae : ∀ᵐ x : T 2,
    (U x = 0 ∨ U x = 1) ∧ (W x = 0 ∨ W x = 1) ∧
    (A x = 3/5 * (U x - 2/5)) ∧ (B x = 1/5 * (W x - 1/5)) ∧
    (chi x = U x + W x - 2*U x*W x) ∧ (chi x = if x ∈ s then 1 else 0) := by
  filter_upwards [coe_U, coe_W, coe_A, coe_B, coe_chi] with x hu hw ha hb hc
  refine ⟨?_, ?_, ha, hb, ?_, hc⟩
  · rw [hu, bit, Set.indicator]
    split <;> simp
  · rw [hw, bit, Set.indicator]
    split <;> simp
  · change U x = (if x ∈ col then 1 else 0) at hu
    change W x = (if x ∈ row then 1 else 0) at hw
    by_cases hx : x ∈ col <;> by_cases hy : x ∈ row <;>
      norm_num [hc, hu, hw, mem_s, hx, hy]

theorem integral_U : (∫ x : T 2, U x) = 2/5 := by
  rw [integral_congr_ae coe_U]
  simpa [integral_bit (a := 2/5) (by norm_num) (by norm_num)] using
    integral_pair (bit (2/5)) (fun _ => 1)

theorem integral_W : (∫ x : T 2, W x) = 1/5 := by
  rw [integral_congr_ae coe_W]
  have h := integral_pair (fun _ => 1) (bit (1/5))
  rw [integral_bit (by norm_num) (by norm_num)] at h
  simpa using h

theorem integral_UW : (∫ x : T 2, U x * W x) = 2/25 := by
  have h : ∀ᵐ x : T 2, U x * W x = bit (2/5) (x 0) * bit (1/5) (x 1) := by
    filter_upwards [coe_U, coe_W] with x hu hw
    rw [hu,hw]
  rw [integral_congr_ae h, integral_pair, integral_bit (by norm_num) (by norm_num),
    integral_bit (by norm_num) (by norm_num)]
  norm_num

theorem integral_chi : (∫ x : T 2, chi x) = 11/25 := by
  have he : ∀ᵐ x : T 2, chi x = U x + W x - 2*(U x*W x) := by
    filter_upwards [ae] with x h
    rw [h.2.2.2.2.1, mul_assoc]
  have hu := (Lp.memLp U).integrable (by norm_num)
  have hw := (Lp.memLp W).integrable (by norm_num)
  have huw : Integrable (fun x : T 2 => U x * W x) volume :=
    (Lp.memLp U).integrable_mul (Lp.memLp W)
  have hplus : Integrable (fun x : T 2 => U x + W x) volume := hu.add hw
  rw [integral_congr_ae he, integral_sub hplus (huw.const_mul 2),
    integral_add hu hw, integral_const_mul, integral_UW, integral_U, integral_W]
  norm_num

theorem volume_s : volume.real s = 11/25 := by
  rw [← integral_indicator_one measurable_s, ← integral_chi]
  exact integral_congr_ae (Filter.EventuallyEq.symm coe_chi)

end Milton.Square
