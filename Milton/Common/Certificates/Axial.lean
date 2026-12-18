import Milton.Common.Certificates.StressCutoff
import Milton.Common.Certificates.Bending
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Axial stress along a smooth family of translated sections

Following one material point of a transverse section keeps every
factor of the density fixed. The directional derivative of the
weighted tangent therefore only differentiates the taper and the
tangent vector. The row divergence is independent of derivatives
of the transverse profile.
-/

noncomputable section
namespace Milton.Elastic.Frame
open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

def sectionDensity (i : Fin d) (b : ℝ → X d) (p : Fin d → ℝ → ℝ) (x : X d) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, p j (x j - b (x i) j)

def axialStress (i : Fin d) (b v : ℝ → X d) (p : Fin d → ℝ → ℝ)
    (a : ℝ → ℝ) : Field d :=
  fun x => sym (fun j k => sectionDensity i b p x * a (x i) * v (x i) j * v (x i) k)

variable {i : Fin d} {b v : ℝ → X d} {p : Fin d → ℝ → ℝ} {a : ℝ → ℝ}

open StressPotential.Constant (coord coord_deriv)

theorem sectionDensity_smooth (i : Fin d) (hb : ContDiff ℝ ∞ b)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) :
    ContDiff ℝ ∞ (sectionDensity i b p) := by
  have hs (s : Finset (Fin d)) :
      ContDiff ℝ ∞ (fun x : X d => ∏ j ∈ s, p j (x j - b (x i) j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact ((hp j).comp ((coord j).sub ((contDiff_pi.mp hb j).comp (coord i)))).mul ih
  exact hs _

theorem axialStress_entry (x : X d) (j k : Fin d) :
    entryFn (axialStress i b v p a) j k x =
      sectionDensity i b p x * a (x i) * v (x i) j * v (x i) k := by
  change (sectionDensity i b p x * a (x i) * v (x i) j * v (x i) k +
      sectionDensity i b p x * a (x i) * v (x i) k * v (x i) j) / 2 = _
  ring

theorem axialStress_smooth (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (axialStress i b v p a) := by
  apply contDiff_of_entry
  intro j k
  have he : entryFn (axialStress i b v p a) j k =
      fun x => sectionDensity i b p x * a (x i) * v (x i) j * v (x i) k :=
    funext fun x => axialStress_entry x j k
  rw [he]
  exact (((sectionDensity_smooth i hb hp).mul (ha.comp (coord i))).mul
    ((contDiff_pi.mp hv j).comp (coord i))).mul ((contDiff_pi.mp hv k).comp (coord i))

namespace Axial

/-- The longitudinal component of b may differ from t by a constant.
Fix the longitudinal coordinate explicitly, so that no normalization of
b itself is needed for the derivative identity. -/
def track (i : Fin d) (b : ℝ → X d) (x : X d) (t : ℝ) : X d :=
  fun k => if k = i then t else x k + (b t k - b (x i) k)

@[simp] theorem track_i (t : ℝ) (x : X d) : track i b x t i = t := by simp [track]

@[simp] theorem track_center (x : X d) : track i b x (x i) = x := by
  funext k
  by_cases h : k = i <;> simp [track, h]

theorem track_deriv (hd : ∀ t, HasDerivAt b (v t) t) (hi : ∀ t, v t i = 1)
    (x : X d) (t : ℝ) : HasDerivAt (track i b x) (v t) t := by
  rw [hasDerivAt_pi]
  intro k
  by_cases h : k = i
  · subst k
    simp only [track_i, hi]
    exact hasDerivAt_id' t
  · simp only [track, ite_eq_right h]
    exact ((hasDerivAt_pi.mp (hd t) k).sub_const (b (x i) k)).const_add (x k)

theorem track_density (x : X d) (t : ℝ) :
    sectionDensity i b p (track i b x t) = sectionDensity i b p x := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  rw [track_i]
  congr 1
  simp only [track, ite_eq_right hji]
  ring

theorem tangent_div_zero (hv : ContDiff ℝ ∞ v) (hi : ∀ t, v t i = 1) (k : Fin d)
    (x : X d) : partialX k (fun y => v (y i) k) x = 0 := by
  by_cases h : k = i
  · subst k
    simp only [hi]
    exact partialX_const _ _ _
  · have ht := chain_partial (contDiff_pi.mp hv k) (coord i) k x
    rw [coord_deriv, ite_eq_right (Ne.symm h), mul_zero] at ht
    exact ht

theorem div_product {f : X d → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hi : ∀ t, v t i = 1) (x : X d) :
    (∑ k, partialX k (fun y => f y * v (y i) k) x) = fderiv ℝ f x (v (x i)) := by
  rw [fderiv_eq_sum_partialX]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : ContDiff ℝ ∞ (fun y : X d => v (y i) k) :=
    (contDiff_pi.mp hv k).comp (coord i)
  rw [partialX_mul hf hs, tangent_div_zero hv hi, mul_zero, zero_add]

end Axial

theorem axialStress_div (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (ha : ContDiff ℝ ∞ a)
    (hd : ∀ t, HasDerivAt b (v t) t) (hi : ∀ t, v t i = 1)
    (x : X d) (j : Fin d) :
    (∑ k, partialX k (entryFn (axialStress i b v p a) j k) x) =
      sectionDensity i b p x *
        (deriv a (x i) * v (x i) j + a (x i) * deriv (fun s => v s j) (x i)) := by
  let f := fun y => sectionDensity i b p y * a (y i) * v (y i) j
  have hf : ContDiff ℝ ∞ f :=
    ((sectionDensity_smooth i hb hp).mul (ha.comp (coord i))).mul
      ((contDiff_pi.mp hv j).comp (coord i))
  have he (k : Fin d) : entryFn (axialStress i b v p a) j k =
      fun y => f y * v (y i) k := funext fun y => axialStress_entry y j k
  simp_rw [he]
  rw [Axial.div_product hf hv hi]
  have hd1 := ((hf.differentiable (by simp) (Axial.track i b x (x i))).hasFDerivAt.comp_hasDerivAt
     (x i) (Axial.track_deriv hd hi x (x i)))
  rw [Axial.track_center] at hd1
  have hf' : f ∘ Axial.track i b x =
      fun t => sectionDensity i b p x * (a t * v t j) := by
    funext t
    simp only [Function.comp_apply, f, Axial.track_density, Axial.track_i, mul_assoc]
  rw [hf'] at hd1
  exact hd1.unique (((ha.differentiable (by simp) (x i)).hasDerivAt.mul
    (((contDiff_pi.mp hv j).differentiable (by simp) (x i)).hasDerivAt)).const_mul _)

end Milton.Elastic.Frame
