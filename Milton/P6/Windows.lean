import Milton.P6.Waves
import Mathlib.Tactic.NormNum

/-!
Measurable subregions and Fourier modulation as bounded operations on
scalar L².  All pointwise identities between equivalence classes hold
almost everywhere.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter UnitAddTorus Set
open scoped Topology Classical InnerProductSpace ENNReal

section Indicators
variable {X : Type*} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]

/-- The scalar indicator of a measurable region of a finite measure space.
The zero branch only totalizes this map on nonmeasurable arguments. -/
def indicator2 (s : Set X) : Lp ℂ 2 (volume : Measure X) :=
  if hs : MeasurableSet s then indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ) else 0

theorem indicator2_ae {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x : X, indicator2 s x = if x ∈ s then 1 else 0 := by
  rw [indicator2, dite_eq_left hs]
  exact indicatorConstLp_coeFn

theorem indicator2_inner {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪indicator2 s, indicator2 t⟫_ℂ = (volume.real (s ∩ t) : ℂ) := by
  rw [indicator2, indicator2, dite_eq_left hs, dite_eq_left ht]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one hs ht

@[simp] theorem indicator2_empty :
    indicator2 (∅ : Set X) = 0 := by
  rw [indicator2, dite_eq_left MeasurableSet.empty, indicatorConstLp_empty]

@[simp] theorem indicator2_univ :
    indicator2 (univ : Set X) = Lp.const 2 (volume : Measure X) (1 : ℂ) := by
  rw [indicator2, dite_eq_left MeasurableSet.univ, indicatorConstLp_univ]

theorem indicator2_union {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : Disjoint s t) : indicator2 (s ∪ t) = indicator2 s + indicator2 t := by
  simp only [indicator2, dite_eq_left hs, dite_eq_left ht, dite_eq_left (hs.union ht)]
  exact indicatorConstLp_disjoint_union hs ht _ _ h 1

theorem indicator2_sub {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : t ⊆ s) : indicator2 s - indicator2 t = indicator2 (s \ t) := by
  rw [sub_eq_iff_eq_add, ← indicator2_union (hs.diff ht) ht disjoint_sdiff_left,
    Set.sdiff_union_of_subset h]

theorem norm_indicator2 {s : Set X} (hs : MeasurableSet s) :
    ‖indicator2 s‖ = Real.sqrt (volume.real s) := by
  rw [indicator2, dite_eq_left hs, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow]

theorem norm_indicator2_sub {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : t ⊆ s ∨ s ⊆ t) :
    ‖indicator2 s - indicator2 t‖ = Real.sqrt |volume.real s - volume.real t| := by
  rcases h with h | h
  · rw [indicator2_sub hs ht h, norm_indicator2 (hs.diff ht), measureReal_sdiff h ht,
      abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h))]
  · rw [norm_sub_rev, abs_sub_comm, indicator2_sub ht hs h, norm_indicator2 (ht.diff hs),
      measureReal_sdiff h hs, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h))]

end Indicators

/-- The L² representative of a cell indicator. -/
abbrev mask (s : Set T) : H := indicator2 s

theorem mask_inner {s : Set T} (hs : MeasurableSet s) :
    ⟪mode 0, mask s⟫_ℂ = (volume.real s : ℂ) := by
  rw [mode_zero, ← indicator2_univ, mask, indicator2_inner MeasurableSet.univ hs, univ_inter]

section Weights

variable (w : T → ℂ) (hw : Measurable w) (h1 : ∀ x, ‖w x‖ ≤ 1)

include hw h1 in
private theorem mult_mem (u : H) : MemLp (fun x => w x * u x) 2 (volume : Measure T) := by
  refine (Lp.memLp u).mono (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  exact Eventually.of_forall fun x => by
    change ‖w x * u x‖ ≤ ‖u x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)

private def mult : H →ₗ[ℂ] H where
  toFun u := (mult_mem w hw h1 u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mult_mem w hw h1 (u+v)).coeFn_toLp,
      Lp.coeFn_add ((mult_mem w hw h1 u).toLp _) ((mult_mem w hw h1 v).toLp _),
      (mult_mem w hw h1 u).coeFn_toLp, (mult_mem w hw h1 v).coeFn_toLp, Lp.coeFn_add u v]
      with x h₀ h₂ hu hv huv
    exact h₀.trans (by rw [h₂, Pi.add_apply, hu, hv, huv, Pi.add_apply, mul_add])
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [(mult_mem w hw h1 (a • u)).coeFn_toLp,
      Lp.coeFn_smul a ((mult_mem w hw h1 u).toLp _),
      (mult_mem w hw h1 u).coeFn_toLp, Lp.coeFn_smul a u] with x h₀ h₂ hu hau
    exact h₀.trans (by
      rw [RingHom.id_apply, h₂, Pi.smul_apply, hu, hau, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])

private theorem mult_le (u : H) : ‖mult w hw h1 u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(mult_mem w hw h1 u).coeFn_toLp] with x hx
  change ‖((mult_mem w hw h1 u).toLp _) x‖ ≤ ‖u x‖
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)

def weight : H →L[ℂ] H := (mult w hw h1).mkContinuous 1 (mult_le w hw h1)

theorem weight_apply (u : H) : ∀ᵐ x : T, weight w hw h1 u x = w x * u x :=
  (mult_mem w hw h1 u).coeFn_toLp

theorem norm_weight_le : ‖weight w hw h1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (mult_le w hw h1)

end Weights

private theorem mode_unit (k : Fin 3 → ℤ) (x : T) : ‖mFourier k x‖ ≤ 1 := by
  exact (ContinuousMap.norm_coe_le_norm (mFourier k) x).trans_eq mFourier_norm

def modulate (k : Fin 3 → ℤ) : H →L[ℂ] H :=
  weight (mFourier k) (mFourier k).continuous.measurable (mode_unit k)

theorem modulate_apply (k : Fin 3 → ℤ) (u : H) :
    ∀ᵐ x : T, modulate k u x = mFourier k x * u x := weight_apply _ _ _ _

theorem modulate_le (k : Fin 3 → ℤ) : ‖modulate k‖ ≤ 1 := norm_weight_le _ _ _

theorem modulate_mode (k l : Fin 3 → ℤ) : modulate k (mode l) = mode (l+k) := by
  apply Lp.ext
  filter_upwards [modulate_apply k (mode l), coeFn_mFourierLp 2 l, coeFn_mFourierLp 2 (l+k)]
    with x h h₁ h₂
  exact h.trans (by rw [mode, mode, h₁, h₂, mFourier_add, mul_comm])

end Milton.P6
