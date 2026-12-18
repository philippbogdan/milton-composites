import Milton.Common.Periodic.Model
import Milton.Common.Periodic.Operator

/-! Loads, means and bounded coefficient multiplication in the Hilbert
space of whole-cell tensor fields. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

abbrev L2Field (d : ℕ) : Type := ↥(Lp (V d) 2 (volume : Measure (T d)))

variable {d : ℕ}

def constantField (d : ℕ) : V d →L[ℝ] L2Field d := Lp.constL 2 volume ℝ

def meanField (d : ℕ) : L2Field d →L[ℝ] V d :=
  Milton.Periodic.mean (V d) volume

theorem constantField_ae (F : V d) : ⇑(constantField d F) =ᵐ[volume] fun _ => F :=
  Lp.coeFn_const 2 volume F

theorem meanField_inner (F : V d) (z : L2Field d) :
    ⟪F, meanField d z⟫_ℝ = ⟪constantField d F, z⟫_ℝ :=
  Milton.Periodic.mean_inner F z

theorem constantField_inner (F G : V d) :
    ⟪constantField d F, constantField d G⟫_ℝ = ⟪F, G⟫_ℝ := by
  rw [L2.inner_def]
  calc
    _ = ∫ _ : T d, ⟪F, G⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [constantField_ae F, constantField_ae G] with t h₁ h₂
      rw [h₁, h₂]
    _ = _ := by simp

theorem meanField_constantField (F : V d) : meanField d (constantField d F) = F := by
  apply ext_inner_left ℝ
  intro G
  rw [meanField_inner, constantField_inner]

theorem constantField_norm (F : V d) : ‖constantField d F‖ = ‖F‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (constantField d F)), ← real_inner_self_eq_norm_sq,
    constantField_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem L2Field_sq (z : L2Field d) : ‖z‖ ^ 2 = ∫ t, ‖z t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq z, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => real_inner_self_eq_norm_sq _)

theorem toLp_inner {z w : Wave d} (hz : MemLp z 2 volume) (hw : MemLp w 2 volume) :
    ⟪hz.toLp z, hw.toLp w⟫_ℝ = ∫ t, ⟪z t, w t⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz.coeFn_toLp, hw.coeFn_toLp] with t h₁ h₂
  rw [h₁, h₂]

theorem toLp_sq {z : Wave d} (hz : MemLp z 2 volume) :
    ‖hz.toLp z‖ ^ 2 = ∫ t, ‖z t‖ ^ 2 := by
  rw [L2Field_sq]
  apply integral_congr_ae
  filter_upwards [hz.coeFn_toLp] with t h₁
  rw [h₁]

theorem wave_memLp {z : Wave d} (hz : Continuous z) : MemLp z 2 volume :=
  hz.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Multiplication

variable {a : T d → Tensor d} {h : ℝ}

variable {A : L2Field d →L[ℝ] L2Field d}
    (he : ∀ z, ⇑(A z) =ᵐ[volume] fun t => a t (z t))

include he

theorem multiplier_symmetric (ha : ∀ t, selfAdj (a t)) (x y : L2Field d) :
    ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he x, he y] with t hx hy
  rw [hx, hy, ha t]

theorem multiplier_coercive (ha : ∀ t F, h * ‖F‖^2 ≤ quad (a t) F) (x : L2Field d) :
    h * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ := by
  rw [L2Field_sq, ← integral_const_mul, L2.inner_def]
  refine integral_mono_ae ((Lp.memLp x).norm.integrable_sq.const_mul h) (L2.integrable_inner ..) ?_
  filter_upwards [he x] with t hx
  rw [hx]
  exact ha t _

theorem multiplier_integral {z : Wave d} (hz : MemLp z 2 volume) :
    ⟪hz.toLp z, A (hz.toLp z)⟫_ℝ = ∫ t, quad (a t) (z t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he (hz.toLp z), hz.coeFn_toLp] with t h₁ h₂
  rw [h₁, h₂]
  rfl

theorem multiplier_integrable {z : Wave d} (hz : MemLp z 2 volume) :
    Integrable (fun t => quad (a t) (z t)) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hz.toLp z) (A (hz.toLp z))).congr
  filter_upwards [he (hz.toLp z), hz.coeFn_toLp] with t h₁ h₂
  rw [h₁, h₂]
  rfl

end Multiplication

end Milton.Bounds
