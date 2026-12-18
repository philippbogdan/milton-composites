import Milton.P9.Design
import Milton.P9.PatchBars

/-!
# Superposition on one system of bars

Every generator has a stress on the common geometry. The same linear
combination that represents the target mean combines the local bar
pressures. Uniform bounds depend on the number of generators, which is
fixed before the period or the number of face tiles is chosen.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {ι κ : Type} {L : Lattice d} {A K : Set (X d)}
  {q : ι → Bar d} {p : ℝ → ℝ} {C : ℝ} {H : V d} {y : Field d}

structure BarField (L : Lattice d) (A K : Set (X d)) (q : ι → Bar d)
    (p : ℝ → ℝ) (C : ℝ) (H : V d) (y : Field d) : Prop where
  smooth : ContDiff ℝ ∞ y
  per : periodic L y
  mean : (∫ x, y x ∂periodMeasure L) = H
  div : ∀ x i, divStress y x i = 0
  center : ∀ x ∈ K, y x = H
  bound : ∀ x, ‖y x‖ ≤ C
  support : ∀ x, y x ≠ 0 → x ∈ orbit L A ∨ ∃ j, inBar L (q j) x
  axial : ∀ j, ∃ t : ℝ, |t| ≤ C ∧ ∀ z ∈ barBox d,
    y ((q j).point z) = t • (q j).profile p z

namespace BarField

theorem mono {D : ℝ} (h : BarField L A K q p C H y) (he : C ≤ D) :
    BarField L A K q p D H y := by
  refine ⟨h.smooth,h.per,h.mean,h.div,h.center,fun x => (h.bound x).trans he,h.support,?_⟩
  intro j
  obtain ⟨t,ht,hp⟩ := h.axial j
  exact ⟨t,ht.trans he,hp⟩

theorem scale (h : BarField L A K q p C H y) (a : ℝ) :
    BarField L A K q p (|a| * C) (a • H) (fun x => a • y x) := by
  refine ⟨h.smooth.const_smul _,fun n x => congrArg (a • ·) (h.per n x),?_,?_,
    fun x hx => congrArg (a • ·) (h.center x hx),?_,?_,?_⟩
  · rw [integral_smul,h.mean]
  · intro x i
    rw [divStress_smul h.smooth,Pi.smul_apply,h.div,smul_zero]
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · intro x hx
    exact h.support x (fun he => hx (by rw [he,smul_zero]))
  · intro j
    obtain ⟨t,ht,hp⟩ := h.axial j
    refine ⟨a*t,?_,fun z hz => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    · rw [hp z hz,smul_smul]

variable [Fintype κ]

theorem sum {c : κ → ℝ} {s : κ → V d} {z : κ → Field d}
    (h : ∀ k, BarField L A K q p (c k) (s k) (z k)) :
    BarField L A K q p (∑ k, c k) (∑ k, s k) (fun x => ∑ k, z k x) := by
  refine ⟨ContDiff.sum (fun k _ => (h k).smooth),?_,?_,?_,?_,?_,?_,?_⟩
  · intro n x
    exact Finset.sum_congr rfl (fun k _ => (h k).per n x)
  · rw [integral_finsetSum _ (fun k _ =>
      integrable_period_continuous L (h k).smooth.continuous)]
    exact Finset.sum_congr rfl (fun k _ => (h k).mean)
  · intro x i
    rw [divStress_sum (fun k => (h k).smooth),Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => (h k).div x i
  · intro x hx
    exact Finset.sum_congr rfl (fun k _ => (h k).center x hx)
  · intro x
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (h k).bound x)
  · intro x hx
    by_contra he
    exact hx (Finset.sum_eq_zero fun k _ => by_contra fun hz => he ((h k).support x hz))
  · intro j
    choose t ht hp using fun k => (h k).axial j
    refine ⟨∑ k, t k,(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ht k),
      fun u hu => ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => hp k u hu

theorem combine {s : κ → V d} {B : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ∃ z, BarField L A K q p C (s k) z)
    (a : κ → ℝ) (ha : ∀ k, |a k| ≤ B * ‖H‖) (he : H = ∑ k, a k • s k) :
    ∃ y, BarField L A K q p (((Fintype.card κ:ℝ)*B*C) * ‖H‖) H y := by
  choose z hz using h
  have hs := sum (fun k => (hz k).scale (a k))
  rw [← he] at hs
  refine ⟨_,hs.mono ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_right (ha k) hC)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end BarField
end Milton.P9
