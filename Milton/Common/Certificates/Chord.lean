import Milton.Common.CompactDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Module

/-! A chord derivative and both integrated endpoints for constructing
a smooth symmetric correction of a balanced load on a convex body. -/

noncomputable section
namespace Milton.Elastic.Chord
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {f : X d → X d} {ρ : X d → ℝ}

def M (f : X d → X d) (i j : Fin d) : ℝ := ∫ x, x i * f x j

def F (f : X d → X d) (ρ : X d → ℝ) (z v : X d) (t : ℝ) :=
  ∑ j, f (z + (1-t) • v) j * partialX j ρ (z - t • v)

/-- Parameterize the same chord by its translated end. -/
def G (f : X d → X d) (ρ : X d → ℝ) (v y : X d) :=
  ∑ j, f (y + v) j * partialX j ρ y

theorem F_eq (z v : X d) (t : ℝ) :
    F f ρ z v t = G f ρ v (z - t • v) := by
  have he : z + (1-t) • v = z - t • v + v := by module
  simp only [F, G, he]

theorem G_smooth (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (v : X d) :
    ContDiff ℝ ∞ (G f ρ v) := by
  apply ContDiff.sum
  intro j _
  exact ((contDiff_pi.mp hf j).comp (contDiff_id.add contDiff_const)).mul
    (partialX_contDiff hρ j)

theorem F_smooth_z (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (v : X d) (t : ℝ) :
    ContDiff ℝ ∞ (fun z => F f ρ z v t) := by
  simp only [F_eq]
  exact (G_smooth hf hρ v).comp (contDiff_id.sub contDiff_const)

theorem F_smooth_t (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (z v : X d) :
    ContDiff ℝ ∞ (F f ρ z v) := by
  rw [show F f ρ z v = G f ρ v ∘ (fun t : ℝ => z - t • v) from funext (F_eq z v)]
  exact (G_smooth hf hρ v).comp (contDiff_const.sub (contDiff_id.smul contDiff_const))

theorem deriv_F (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (z v : X d) (t : ℝ) :
    deriv (F f ρ z v) t = -fderiv ℝ (fun y => F f ρ y v t) z v := by
  have hg := ((G_smooth hf hρ v).differentiable (by simp) (z - t • v)).hasFDerivAt
  have hz : HasFDerivAt (fun y => F f ρ y v t) (fderiv ℝ (G f ρ v) (z-t • v)) z := by
    simp only [F_eq]
    exact hg.comp z ((hasFDerivAt_id z).sub_const (t • v))
  have ht : HasDerivAt (fun s : ℝ => z - s • v) (-v) t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_sub z
  rw [hz.fderiv, show F f ρ z v = G f ρ v ∘ (fun s : ℝ => z - s • v) from funext (F_eq z v)]
  rw [(hg.comp_hasDerivAt t ht).deriv, map_neg]

theorem div_t (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (i : Fin d) (z v : X d) (t : ℝ) :
    (∑ j, partialX j (fun y => v i * v j * F f ρ y v t) z) =
      -(v i * deriv (F f ρ z v) t) := by
  rw [deriv_F hf hρ z v t, mul_neg, neg_neg, fderiv_eq_sum_partialX, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialX_mul contDiff_const (F_smooth_z hf hρ v t), partialX_const]
  ring

theorem div_integral (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (i : Fin d) (z v : X d) :
    (∫ t in (0:ℝ)..1, ∑ j, partialX j (fun y => v i * v j * F f ρ y v t) z) =
      v i * F f ρ z v 0 - v i * F f ρ z v 1 := by
  have hg := F_smooth_t hf hρ z v
  have hd : Continuous (deriv (F f ρ z v)) :=
    (hg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  simp_rw [div_t hf hρ]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hg.differentiable (by simp) t)
      (hd.intervalIntegrable _ _)]
  ring

/-- Translating the positive endpoint leaves the first moment unchanged
for a density of mean zero. -/
theorem plus {u : X d → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hz : (∫ y, u y) = 0) (z : X d) (i : Fin d) :
    Integrable (fun v : X d => v i * u (z+v)) ∧
      (∫ v : X d, v i * u (z+v)) = ∫ y, y i * u y := by
  have hi : Integrable (fun y => y i * u y) :=
    ((continuous_apply i).mul hu).integrable_of_hasCompactSupport (hc.mul_left)
  have hj : Integrable (fun y => z i * u y) := (hu.integrable_of_hasCompactSupport hc).const_mul (z i)
  let g := fun y => y i * u y - z i * u y
  have he : (fun v : X d => v i * u (z+v)) = fun v => g (z+v) := by
    funext v
    simp only [g, Pi.add_apply]
    ring
  rw [he]
  have hg : Integrable g := hi.sub hj
  have hgt := (measurePreserving_add_left volume z).integrable_comp_of_integrable hg
  refine ⟨hgt, ?_⟩
  rw [integral_add_left_eq_self g z]
  dsimp only [g]
  rw [integral_sub hi hj, integral_const_mul, hz, mul_zero, sub_zero]

/-- Reflecting a zero-mean density reverses its first moment. -/
theorem minus {u : X d → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hz : (∫ y, u y) = 0) (z : X d) (i : Fin d) :
    Integrable (fun v : X d => v i * u (z-v)) ∧
      (∫ v : X d, v i * u (z-v)) = -(∫ y, y i * u y) := by
  obtain ⟨hi,he⟩ := plus hu hc hz z i
  let g := fun v : X d => v i * u (z+v)
  have hr : (fun v : X d => v i * u (z-v)) = fun v => -g (-v) := by
    funext v
    simp [g, sub_eq_add_neg]
  rw [hr]
  have hm := Measure.measurePreserving_neg (volume : Measure (X d))
  refine ⟨(hm.integrable_comp_of_integrable hi).neg, ?_⟩
  rw [integral_neg, integral_neg_eq_self g volume, he]

/-- The first moment of a derivative of a unit bump. -/
theorem first_derivative_moment (hρ : ContDiff ℝ ∞ ρ)
    (hcρ : HasCompactSupport ρ) (hone : (∫ x, ρ x) = 1) (i j : Fin d) :
    (∫ y, y i * partialX j ρ y) = -(if i = j then 1 else 0) := by
  let P : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : ContDiff ℝ ∞ (fun y : X d => y i) := P.contDiff
  have hp' (x : X d) : partialX j (fun y : X d => y i) x = if i = j then 1 else 0 := by
    change fderiv ℝ P x (Pi.single j 1) = _
    rw [P.hasFDerivAt.fderiv]
    change (Pi.single j (1:ℝ) : X d) i = _
    simp [Pi.single_apply]
  have h0 := integral_partialX_compact (hp.mul hρ) (hcρ.mul_left) j
  have hi : Integrable (fun y => y i * partialX j ρ y) :=
    (hp.continuous.mul (partialX_contDiff hρ j).continuous).integrable_of_hasCompactSupport
      ((compact_partialX hcρ j).mul_left)
  have hj : Integrable (fun y => ρ y * (if i = j then 1 else 0)) := (hρ.continuous.integrable_of_hasCompactSupport hcρ).mul_const
    (if i = j then (1 : ℝ) else 0)
  simp_rw [partialX_mul hp hρ, hp'] at h0
  rw [integral_add hi hj, integral_mul_const, hone, one_mul] at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem f_coordinate_zero (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hzero : (∫ x, f x) = 0) (j : Fin d) : (∫ x, f x j) = 0 := by
  let P : X d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change (∫ x, P (f x)) = 0
  rw [P.integral_comp_comm (hf.continuous.integrable_of_hasCompactSupport hcf), hzero, map_zero]

theorem start (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hzero : (∫ x, f x) = 0) (ρ : X d → ℝ) (i : Fin d) (z : X d) :
    Integrable (fun v => v i * F f ρ z v 0) ∧
    (∫ v, v i * F f ρ z v 0) = ∑ j, M f i j * partialX j ρ z := by
  have h (j : Fin d) := plus (u := fun x => f x j) (contDiff_pi.mp hf j).continuous
    (hcf.comp_left (g := fun x : X d => x j) rfl) (f_coordinate_zero hf hcf hzero j) z i
  let U := fun (j : Fin d) (v : X d) => v i * f (z+v) j * partialX j ρ z
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (U j) :=
    (h j).1.mul_const _
  have he : (fun v => v i * F f ρ z v 0) = fun v => ∑ j, U j v := by
    funext v
    simp only [F, sub_zero, one_smul, zero_smul, Finset.mul_sum, mul_assoc, U]
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [U]
  rw [integral_mul_const, (h j).2]
  rfl

theorem finish (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hone : (∫ x, ρ x) = 1) (f : X d → X d) (i : Fin d) (z : X d) :
    Integrable (fun v => v i * F f ρ z v 1) ∧
    (∫ v, v i * F f ρ z v 1) = f z i := by
  have h (j : Fin d) := minus (partialX_contDiff hρ j).continuous (compact_partialX hcρ j)
      (integral_partialX_compact hρ hcρ j) z i
  let U := fun (j : Fin d) (v : X d) => f z j * (v i * partialX j ρ (z-v))
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (U j) :=
    (h j).1.const_mul _
  have he : (fun v => v i * F f ρ z v 1) = fun v => ∑ j, U j v := by
    funext v
    simp only [F, sub_self, zero_smul, add_zero, one_smul, Finset.mul_sum, U]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ j, f z j * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [U]
      rw [integral_const_mul, (h j).2, first_derivative_moment hρ hcρ hone, neg_neg]
    _ = _ := by simp

theorem endpoints (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hcf : HasCompactSupport f) (hcρ : HasCompactSupport ρ)
    (hzero : (∫ x, f x) = 0) (hone : (∫ x, ρ x) = 1)
    (i : Fin d) (z : X d) :
    (∫ v, v i * F f ρ z v 0 - v i * F f ρ z v 1) =
      (∑ j, M f i j * partialX j ρ z) - f z i := by
  obtain ⟨hi,hei⟩ := start hf hcf hzero ρ i z
  obtain ⟨hj,hej⟩ := finish hρ hcρ hone f i z
  rw [integral_sub hi hj, hei, hej]

end Milton.Elastic.Chord
