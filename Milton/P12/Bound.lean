import Milton.P12.Mean
import Milton.P12.Material

/-! Universal lower bound, including the integrability of each linear test. -/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain Set MeasureTheory

/-- A real cell moment together with the integrability that makes it valid. -/
def Moment (f : Point → ℝ) (m : ℝ) : Prop :=
  Integrable f (volume.restrict square) ∧ (∫ x in square, f x) = m

variable {u v : Point → ℝ} {a b : ℝ}

theorem moment_const (a : ℝ) : Moment (fun _ => a) a :=
  ⟨integrable_const _, integral_const_square _⟩

theorem Moment.add (hu : Moment u a) (hv : Moment v b) :
    Moment (fun x => u x + v x) (a + b) :=
  ⟨hu.1.add hv.1, by rw [integral_add hu.1 hv.1, hu.2, hv.2]⟩

theorem Moment.sub (hu : Moment u a) (hv : Moment v b) :
    Moment (fun x => u x - v x) (a - b) :=
  ⟨hu.1.sub hv.1, by rw [integral_sub hu.1 hv.1, hu.2, hv.2]⟩

theorem Moment.mul (c : ℝ) (hu : Moment u a) :
    Moment (fun x => c * u x) (c * a) :=
  ⟨hu.1.const_mul _, by rw [integral_const_mul, hu.2]⟩

theorem Moment.congr (hu : Moment u a) (h : u =ᵐ[volume.restrict square] v) :
    Moment v a :=
  ⟨hu.1.congr h, (integral_congr_ae h.symm).trans hu.2⟩

theorem Moment.mono (hu : Moment u a) (hv : Moment v b)
    (h : u ≤ᵐ[volume.restrict square] v) : a ≤ b := by
  rw [← hu.2, ← hv.2]
  exact integral_mono_ae hu.1 hv.1 h

/-- Phase parameter at a reference point. -/
def param (S : Set Point) := Sᶜ.indicator (fun _ => (1 / 2 : ℝ))

theorem param_nonneg (S : Set Point) (x : Point) : 0 ≤ param S x :=
  indicator_nonneg (fun _ _ => by norm_num) x

theorem moment_param {S : Set Point} (hS : layout S) :
    Moment (param S) (1 / 4) := by
  have hmeas : NullMeasurableSet S (volume.restrict square) :=
    hS.2.1.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hb : Moment (S.indicator (fun _ => (1 / 2 : ℝ))) (1 / 4) := by
    refine ⟨(integrable_const _).indicator₀ hmeas, ?_⟩
    rw [integral_indicator₀ hmeas, setIntegral_const, measureReal_restrict_apply₀ hmeas,
        inter_eq_self_of_subset_left hS.1, hS.2.2, smul_eq_mul]
    norm_num
  have hc := (moment_const (1 / 2)).sub hb
  rw [show (1:ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at hc
  rw [param, indicator_compl]
  exact hc

variable {J γ : ℝ} {y : Point → Point} {F : Point → Gradient}

theorem shear_moment (hy : deformation J γ y F) :
    Moment (fun x => F x 0 1 + F x 1 0) (Real.sqrt J * γ) := by
  have hm (i j : Fin 2) : Moment (fun x => F x i j) (affine J γ (e j) i) :=
    mean_entry hy i j
  simpa [affine, e] using (hm 0 1).add (hm 1 0)

/-- Every finite energy, on every admissible layout. There is no small-strain
assumption. The argument works for expansion too. -/
theorem lower (ℓ : Law) (hJ : 0 < J) {S : Set Point} (hS : layout S)
    {r : ℝ} (hr : r ∈ costs ℓ S J γ) :
    bound ℓ J γ ≤ r := by
  obtain ⟨z, G, hz, hi, hr⟩ := hr
  have he : Moment (energy ℓ S G) r := ⟨hi, hr.symm⟩
  have hj : Moment (fun x => (G x).det) J := mean_det hz hJ
  let q := Real.sqrt J * γ / (1 / 4 + g ℓ J)
  have hm := (((moment_const (h J)).add
      ((hj.sub (moment_const J)).mul (dh J - q^2 / 2 * dg ℓ J))).add
      ((shear_moment hz).mul q)).sub
      (((moment_param hS).add (moment_const (g ℓ J))).mul (q^2 / 2))
  rw [← bound_support ℓ hJ γ]
  apply hm.mono he
  filter_upwards [hz.2.2.2.2] with x hx
  exact support_density ℓ hJ (param_nonneg S x) (G x) hx q

end Milton.P12
