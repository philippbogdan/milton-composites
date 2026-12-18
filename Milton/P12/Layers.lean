import Milton.P12.Difference
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A periodic family of horizontal layers given by one global deformation. -/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain Set Function MeasureTheory Filter Topology
open scoped NNReal

theorem stack_layout : layout stack := by
  have hp : stack = univ.pi ![Ico (0 : ℝ) 1, Ico 0 (1 / 2)] := by
    ext x
    simp only [stack, square, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const,
      Fin.forall_fin_two]
    change ((0 ≤ x 0 ∧ x 0 < 1) ∧ 0 ≤ x 1 ∧ x 1 < 1) ∧ x 1 < 1 / 2 ↔
      (0 ≤ x 0 ∧ x 0 < 1) ∧ (0 ≤ x 1 ∧ x 1 < 1 / 2)
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h =>
      ⟨⟨h.1, h.2.1, lt_trans h.2.2 (by norm_num)⟩, h.2.2⟩⟩
  refine ⟨fun _ hx => hx.1, ?_, ?_⟩
  · rw [hp]
    apply MeasurableSet.nullMeasurableSet
    refine MeasurableSet.pi countable_univ fun i _ => ?_
    fin_cases i <;> exact measurableSet_Ico
  · rw [hp, measureReal_def, volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ico]

def wave (z : ℝ) : ℝ := |Int.fract z - 1 / 2|

def branch (z : ℝ) : ℝ := if Int.fract z < 1 / 2 then -1 else 1

private theorem wave_dist {x y : ℝ} (hxy : x ≤ y) :
    |wave x - wave y| ≤ |x - y| := by
  rcases (Int.floor_mono hxy).eq_or_lt with he | hl
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    simp only [Int.fract, he, sub_sub_sub_cancel_right]
  · have hsep : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hl
    have h₁ := Int.fract_add_floor x
    have h₂ := Int.fract_add_floor y
    have hw (z : ℝ) : wave z ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [Int.fract_nonneg z], by linarith [Int.fract_lt_one z]⟩
    have hx : Int.fract x - 1 / 2 ≤ wave x := le_abs_self _
    have hy : -(Int.fract y - 1 / 2) ≤ wave y := neg_le_abs _
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
    constructor <;> linarith [hw x, hw y]

theorem wave_lipschitz : LipschitzWith 1 wave := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · exact wave_dist h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact wave_dist h

/-- The unique upper triangular gradient in the construction with prescribed
off-diagonal entry s and diagonal entries √J. -/
def shearMatrix (J s : ℝ) : Gradient :=
  !![Real.sqrt J, s; 0, Real.sqrt J]

theorem shear_det {J : ℝ} (hJ : 0 < J) (s : ℝ) : (shearMatrix J s).det = J := by
  simp [Matrix.det_fin_two, shearMatrix, Real.mul_self_sqrt hJ.le]

def shearMap (J s : ℝ) : Point →L[ℝ] Point :=
  let p : Fin 2 → Point →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  ContinuousLinearMap.pi ![Real.sqrt J • p 0 + s • p 1, Real.sqrt J • p 1]

theorem shearMap_apply (J s : ℝ) (x : Point) :
    shearMap J s x = ![Real.sqrt J * x 0 + s * x 1, Real.sqrt J * x 1] := by
  ext i
  fin_cases i <;> simp [shearMap]

theorem shearMap_matrix (J s : ℝ) (i j : Fin 2) :
    shearMatrix J s i j = shearMap J s (Pi.single j 1) i := by
  rw [shearMap_apply]
  fin_cases i <;> fin_cases j <;> simp [shearMatrix]

/-- Adding this displacement to the affine load changes the shear
by opposite amounts on the two half layers. -/
def layers (J γ a : ℝ) (x : Point) : Point :=
  ![Real.sqrt J * (x 0 + γ * x 1) + a * wave (x 1), Real.sqrt J * x 1]

def layerField (J γ a : ℝ) (x : Point) : Gradient :=
  shearMatrix J (Real.sqrt J * γ + a * branch (x 1))

theorem layers_inj {J : ℝ} (hJ : 0 < J) (γ a : ℝ) : Injective (layers J γ a) := by
  intro x z he
  have hs := (Real.sqrt_pos_of_pos hJ).ne'
  have h₁ : x 1 = z 1 := mul_left_cancel₀ hs (congrFun he 1)
  have h₀ := congrFun he 0
  simp only [layers, Matrix.cons_val_zero, h₁] at h₀
  have hx : x 0 = z 0 := add_right_cancel (mul_left_cancel₀ hs (add_right_cancel h₀))
  ext i
  fin_cases i
  · exact hx
  · exact h₁

theorem layers_lipschitz (J γ a : ℝ) : ∃ L : ℝ≥0, LipschitzWith L (layers J γ a) := by
  let W : ℝ →L[ℝ] Point := (ContinuousLinearMap.id ℝ ℝ).smulRight ![a, 0]
  have h : LipschitzWith _ (fun x : Point => W (wave (x 1))) :=
    W.lipschitzWith.comp (wave_lipschitz.comp (LipschitzWith.eval 1))
  have he : layers J γ a =
      fun x : Point => shearMap J (Real.sqrt J * γ) x + W (wave (x 1)) := by
    ext x i
    rw [shearMap_apply]
    fin_cases i <;> simp [layers, W]
    ring
  rw [he]
  exact ⟨_, (shearMap J (Real.sqrt J * γ)).lipschitzWith.add h⟩

theorem layers_per (J γ a : ℝ) (n : Fin 2 → ℤ) (x : Point) :
    layers J γ a (x + fun i => (n i : ℝ)) =
      layers J γ a x + affine J γ (fun i => (n i : ℝ)) := by
  ext i
  fin_cases i <;> simp [layers, affine, wave, Int.fract_add_intCast] <;> ring

theorem wave_local {z : ℝ} (hz : Int.fract z ≠ 0) (hh : Int.fract z ≠ 1 / 2) :
    ∃ b : ℝ, ∀ᶠ w : ℝ in 𝓝 z, wave w = branch z * w + b := by
  have hfloor : (⌊z⌋ : ℝ) < z := by
    have h := lt_of_le_of_ne (Int.fract_nonneg z) (Ne.symm hz)
    exact sub_pos.mp h
  have h₁ : ∀ᶠ w : ℝ in 𝓝 z, ⌊w⌋ = ⌊z⌋ := by
    filter_upwards [Ioo_mem_nhds hfloor (Int.lt_floor_add_one z)] with w hw
    exact Int.floor_eq_iff.mpr ⟨hw.1.le, hw.2⟩
  rcases lt_or_gt_of_ne hh with h | h
  · refine ⟨(⌊z⌋ : ℝ) + 1 / 2, ?_⟩
    have hz' : z < (⌊z⌋ : ℝ) + 1 / 2 := by
      unfold Int.fract at h
      linarith
    filter_upwards [h₁, eventually_lt_nhds hz'] with w hw hw'
    rw [wave, branch, ite_eq_left h]
    unfold Int.fract
    rw [hw, abs_of_neg (by linarith : w - (⌊z⌋ : ℝ) - 1 / 2 < 0)]
    ring
  · refine ⟨-(⌊z⌋ : ℝ) - 1 / 2, ?_⟩
    have hz' : (⌊z⌋ : ℝ) + 1 / 2 < z := by
      unfold Int.fract at h
      linarith
    filter_upwards [h₁, eventually_gt_nhds hz'] with w hw hw'
    rw [wave, branch, ite_eq_right (not_lt.mpr h.le)]
    unfold Int.fract
    rw [hw, abs_of_pos (by linarith : 0 < w - (⌊z⌋ : ℝ) - 1 / 2)]
    ring

theorem ae_no_branch (c : ℝ) : ∀ᵐ x : Point ∂volume, Int.fract (x 1) ≠ c := by
  rw [ae_iff, volume_pi]
  apply measure_mono_null _ (Measure.pi_eval_preimage_null _ (i := 1)
    ((countable_range fun n : ℤ => (n : ℝ) + c).measure_zero volume))
  intro x hx
  have h : Int.fract (x 1) = c := not_not.mp hx
  refine ⟨⌊x 1⌋, ?_⟩
  change (⌊x 1⌋ : ℝ) + c = x 1
  rw [← h, add_comm, Int.fract_add_floor]

theorem layers_deriv (J γ a : ℝ) : ∀ᵐ x : Point ∂volume,
    ∃ A : Point →L[ℝ] Point, HasFDerivAt (layers J γ a) A x ∧
      ∀ i j, layerField J γ a x i j = A (Pi.single j 1) i := by
  filter_upwards [ae_no_branch 0, ae_no_branch (1 / 2)] with x hx hh
  obtain ⟨b, hw⟩ := wave_local hx hh
  let s := Real.sqrt J * γ + a * branch (x 1)
  refine ⟨shearMap J s, ?_, shearMap_matrix J s⟩
  apply ((shearMap J s).hasFDerivAt.add_const ![a * b, 0]).congr_of_eventuallyEq
  filter_upwards [(continuousAt_apply 1 x).eventually hw] with z hz
  have hz' : wave (z 1) = branch (x 1) * z 1 + b := hz
  ext i
  rw [shearMap_apply]
  fin_cases i <;> simp [layers, hz', s]
  ring

theorem layers_admissible {J : ℝ} (hJ : 0 < J) (γ a : ℝ) :
    deformation J γ (layers J γ a) (layerField J γ a) := by
  refine ⟨layers_inj hJ γ a, layers_lipschitz J γ a, layers_per J γ a,
    layers_deriv J γ a, ae_of_all _ fun _ => ?_⟩
  rwa [layerField, shear_det hJ]

end Milton.P12
