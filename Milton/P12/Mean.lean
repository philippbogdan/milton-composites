import Milton.P12.Difference
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
First moments of all entries and of the determinant. Centred differences
of the periodic fluctuation have vanishing first moments and determinant.
The original deformation is Lipschitz, so the identities pass to the
derivative by dominated convergence.
-/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain MeasureTheory Set Function Filter Topology
open scoped NNReal

private theorem square_limit {a : ℝ → Point → ℝ} {b : Point → ℝ} (L m : ℝ)
    (hc : ∀ t, Continuous (a t))
    (hb : ∀ t ≠ 0, ∀ x, ‖a t x‖ ≤ L)
    (hm : ∀ t ≠ 0, (∫ x in square, a t x) = m)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun t => a t x) (𝓝[≠] 0) (𝓝 (b x))) :
    IntegrableOn b square volume ∧ (∫ x in square, b x) = m := by
  have hlim := ae_restrict_of_ae (s := square) hl
  have hmeas : ∀ t, AEStronglyMeasurable (a t) (volume.restrict square) :=
    fun t => (hc t).aestronglyMeasurable
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  refine ⟨(integrable_const L).mono'
    (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) ?_, ?_⟩
  · filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (hne.mono fun t ht => hb t ht x)
  · have hconv := tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (Eventually.of_forall hmeas) (hne.mono fun t ht => ae_of_all _ (hb t ht))
      (integrable_const L) hlim
    exact tendsto_nhds_unique hconv
      (tendsto_const_nhds.congr' (hne.mono fun t ht => (hm t ht).symm))

def e (j : Fin 2) : Point := Pi.single j 1

def fluct (J γ : ℝ) (y : Point → Point) (i : Fin 2) (x : Point) : ℝ :=
  y x i - affine J γ x i

def approx (t : ℝ) (y : Point → Point) (i j : Fin 2) (x : Point) : ℝ :=
  diff t (e j) (fun z => y z i) x

variable {J γ : ℝ} {y : Point → Point} {F : Point → Gradient}

theorem cont_affine (J γ : ℝ) : Continuous (affine J γ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [affine] <;> fun_prop

theorem cont_fluct (J γ : ℝ) (hy : Continuous y) (i : Fin 2) :
    Continuous (fluct J γ y i) :=
  ((continuous_apply i).comp hy).sub ((continuous_apply i).comp (cont_affine J γ))

theorem cont_approx (t : ℝ) (hy : Continuous y) (i j : Fin 2) :
    Continuous (approx t y i j) :=
  cont_diff _ _ ((continuous_apply i).comp hy)

theorem fluct_per (hy : deformation J γ y F) (i : Fin 2) : Per (fluct J γ y i) := by
  intro n x
  simp only [fluct, hy.2.2.1, Pi.add_apply]
  fin_cases i <;> simp [affine] <;> ring

theorem approx_split {t : ℝ} (ht : t ≠ 0) (J γ : ℝ) (y : Point → Point) (i j : Fin 2)
    (x : Point) :
    approx t y i j x = diff t (e j) (fluct J γ y i) x + affine J γ (e j) i := by
  unfold approx diff fluct
  fin_cases i <;> simp [affine] <;> field_simp <;> ring

theorem approx_bound {t : ℝ} (ht : t ≠ 0) {L : ℝ≥0} (hy : LipschitzWith L y)
    (i j : Fin 2) (x : Point) : ‖approx t y i j x‖ ≤ (L : ℝ) := by
  unfold approx diff
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero two_ne_zero ht))]
  have h : ‖x + t • e j - (x + t • (-e j))‖ = ‖2 * t‖ := by
    rw [add_sub_add_left_eq_sub, smul_neg, sub_neg_eq_add, ← two_smul ℝ,
        smul_smul, norm_smul]
    simp [e, Pi.norm_single]
  exact (norm_le_pi_norm _ i).trans ((hy.norm_sub_le _ _).trans_eq (congrArg _ h))

theorem approx_limit {A : Point →L[ℝ] Point} {x : Point}
    (hy : HasFDerivAt y A x) (i j : Fin 2) :
    Tendsto (fun t => approx t y i j x) (𝓝[≠] 0) (𝓝 (A (e j) i)) := by
  have h (v : Point) := tendsto_pi_nhds.mp (hy.hasLineDerivAt v).tendsto_slope_zero i
  have h' := ((h (e j)).sub (h (-e j))).div_const 2
  simp only [map_neg, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h'
  rw [show (A (e j) i - -A (e j) i) / 2 = A (e j) i by ring] at h'
  apply h'.congr'
  filter_upwards with t
  unfold approx diff
  ring

theorem approx_mean (hy : deformation J γ y F) {t : ℝ} (ht : t ≠ 0) (i j : Fin 2) :
    (∫ x in square, approx t y i j x) = affine J γ (e j) i := by
  obtain ⟨_, hL⟩ := hy.2.1
  have hc := cont_fluct J γ hL.continuous i
  simp_rw [approx_split ht J γ]
  rw [integral_add (integrable_square (cont_diff t (e j) hc)) (integrable_const _),
      (fluct_per hy i).integral_diff hc, integral_const_square, zero_add]

private theorem integral_affine_product {f g : Point → ℝ} (hp : Per f) (hq : Per g)
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) (v w : Point) (a b : ℝ) :
    (∫ x in square, (diff t v f x + a) * (diff t w g x + b)) =
      (∫ x in square, diff t v f x * diff t w g x) + a * b := by
  have h₁ := cont_diff t v hf
  have h₂ := cont_diff t w hg
  simp only [add_mul, mul_add]
  rw [integral_add (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      integral_add (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      integral_add (integrable_square (by fun_prop)) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const_square,
      hp.integral_diff hf, hq.integral_diff hg]
  ring

def approxDet (t : ℝ) (y : Point → Point) (x : Point) : ℝ :=
  approx t y 0 0 x * approx t y 1 1 x - approx t y 0 1 x * approx t y 1 0 x

theorem approxDet_mean (hy : deformation J γ y F) (hJ : 0 < J) {t : ℝ} (ht : t ≠ 0) :
    (∫ x in square, approxDet t y x) = J := by
  obtain ⟨_, hL⟩ := hy.2.1
  have hc := cont_fluct J γ hL.continuous
  have hp := fluct_per hy
  have ha := cont_approx t hL.continuous
  unfold approxDet
  rw [integral_sub (integrable_square (by fun_prop))
    (integrable_square (by fun_prop))]
  simp_rw [approx_split ht J γ]
  rw [integral_affine_product (hp 0) (hp 1) (hc 0) (hc 1),
      integral_affine_product (hp 0) (hp 1) (hc 0) (hc 1),
      (hp 0).integral_cross (hp 1) (hc 0) (hc 1) t (e 0) (e 1)]
  simp [affine, e, Real.mul_self_sqrt hJ.le]

theorem mean_entry (hy : deformation J γ y F) (i j : Fin 2) :
    IntegrableOn (fun x => F x i j) square volume ∧
    (∫ x in square, F x i j) = affine J γ (e j) i := by
  obtain ⟨L, hL⟩ := hy.2.1
  apply square_limit (a := fun t => approx t y i j) (L : ℝ) _
    (fun t => cont_approx t hL.continuous i j) (fun _ ht => approx_bound ht hL i j)
    (fun _ ht => approx_mean hy ht i j)
  filter_upwards [hy.2.2.2.1] with x hx
  obtain ⟨A, hA, hF⟩ := hx
  rw [hF i j]
  exact approx_limit hA i j

theorem mean_det (hy : deformation J γ y F) (hJ : 0 < J) :
    IntegrableOn (fun x => (F x).det) square volume ∧
    (∫ x in square, (F x).det) = J := by
  obtain ⟨L, hL⟩ := hy.2.1
  refine square_limit (a := fun t => approxDet t y) (L * L + L * L) J ?_ ?_
    (fun _ ht => approxDet_mean hy hJ ht) ?_
  · intro t
    have h := cont_approx t hL.continuous
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  · intro t ht x
    have h := approx_bound ht hL
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr <;> apply h
  · filter_upwards [hy.2.2.2.1] with x hx
    obtain ⟨A, hA, hF⟩ := hx
    simp only [Matrix.det_fin_two, hF]
    have h := approx_limit hA
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

end Milton.P12
