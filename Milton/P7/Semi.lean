import Milton.Defs.P7
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
A uniform semiconvexity estimate on the physical plane. Adding a paraboloid
of curvature one makes the functions convex. Translation and suprema preserve
this estimate, so one bound works throughout both obstacle constructions.
-/

noncomputable section
namespace Milton.P7

open Set Metric Filter
open scoped Topology RealInnerProductSpace

def Semi (f : Plane → ℝ) : Prop :=
  ∀ (x y : Plane) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ a * f x + b * f y + a * b * dist x y ^ 2 / 2

def cap (p : Plane) (h : ℝ) (x : Plane) : ℝ := h - dist x p ^ 2 / 2

lemma cap_continuous (p : Plane) (h : ℝ) : Continuous (cap p h) := by
  unfold cap
  fun_prop

lemma cap_affine (p : Plane) (h : ℝ) (x y : Plane) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cap p h (a • x + b • y) =
      a * cap p h x + b * cap p h y + a * b * dist x y ^ 2 / 2 := by
  have e : a • x + b • y - p = a • (x-p) + b • (y-p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have d : dist x y ^ 2 = ‖(x-p) - (y-p)‖ ^ 2 := by
    rw [dist_eq_norm, sub_sub_sub_cancel_right]
  unfold cap
  rw [d, dist_eq_norm, e, norm_add_sq_real, norm_sub_sq_real, dist_eq_norm,
    dist_eq_norm, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  linear_combination (-(h : ℝ) - a * ‖x-p‖^2 / 2 - b * ‖y-p‖^2 / 2) * hab

lemma semi_cap (p : Plane) (h : ℝ) : Semi (cap p h) := by
  intro x y a b ha hb hab
  exact (cap_affine p h x y a b ha hb hab).le

lemma semi_const (h : ℝ) : Semi (fun _ => h) := by
  intro x y a b ha hb hab
  change h ≤ a * h + b * h + a * b * dist x y ^ 2 / 2
  rw [← add_mul, hab, one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma Semi.shift {f : Plane → ℝ} (hf : Semi f) (d : Plane) :
    Semi (fun x => f (x + d)) := by
  intro x y a b ha hb hab
  have h := hf (x+d) (y+d) a b ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    dist_add_right] at h
  exact h

lemma Semi.max {f g : Plane → ℝ} (hf : Semi f) (hg : Semi g) :
    Semi (fun x => max (f x) (g x)) := by
  intro x y a b ha hb hab
  apply max_le
  · exact (hf x y a b ha hb hab).trans (add_le_add_left
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) _)
  · exact (hg x y a b ha hb hab).trans (add_le_add_left
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)) _)

lemma semi_iSup {ι : Type*} [Nonempty ι] (f : ι → Plane → ℝ)
    (hf : ∀ i, Semi (f i)) (hbdd : ∀ x, BddAbove (Set.range (fun i => f i x))) :
    Semi (fun x => ⨆ i, f i x) := by
  intro x y a b ha hb hab
  apply ciSup_le
  intro i
  exact (hf i x y a b ha hb hab).trans (add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) i) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y) i) hb)) _)

lemma Semi.limit {f : ℕ → Plane → ℝ} {v : Plane → ℝ}
    (hf : ∀ n, Semi (f n)) (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Semi v := by
  intro x y a b ha hb hab
  exact le_of_tendsto_of_tendsto' (hl _)
    ((((hl x).const_mul a).add ((hl y).const_mul b)).add_const _)
    (fun n => hf n x y a b ha hb hab)

lemma Semi.contact {f : Plane → ℝ} {p : Plane} {h : ℝ} (hf : Semi f)
    (hle : cap p h ≤ f) : Convex ℝ {x | f x = cap p h x} := by
  intro x hx y hy a b ha hb hab
  change f x = cap p h x at hx
  change f y = cap p h y at hy
  change f _ = cap p h _
  apply le_antisymm _ (hle _)
  rw [cap_affine p h x y a b ha hb hab, ← hx, ← hy]
  exact hf x y a b ha hb hab

lemma Semi.mid {f : Plane → ℝ} (hf : Semi f) (x d : Plane) :
    -‖d‖ ^ 2 ≤ f (x + d) + f (x - d) - 2 * f x := by
  have h := hf (x+d) (x-d) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1/2 : ℝ) • (x+d) + (1/2 : ℝ) • (x-d) = x := by module
  have hd : dist (x+d) (x-d) = 2 * ‖d‖ := by
    rw [dist_eq_norm, show x+d-(x-d) = (2:ℝ) • d by module, norm_smul]
    norm_num
  rw [he, hd] at h
  linarith


/-- A single Lipschitz constant for all bounded semiconvex approximants. -/
lemma Semi.one_sided {f : Plane → ℝ} {B : ℝ} (hf : Semi f) (hb : ∀ x, |f x| ≤ B)
    (x y : Plane) : f x - f y ≤ (2*B + 1) * dist x y := by
  have ub (z) := (abs_le.mp (hb z)).2
  have lb (z) := (abs_le.mp (hb z)).1
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb x)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd := dist_pos.mpr hxy
  by_cases h : 1 ≤ dist x y
  · nlinarith [ub x, lb y]
  let r := dist x y
  let z := r⁻¹ • (x-y) + y
  have hr : 0 < r := hd
  have e : r • z + (1-r) • y = x := by
    dsimp [z]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      add_assoc, ← add_smul, add_sub_cancel, one_smul, sub_add_cancel]
  have d : dist z y = 1 := by
    rw [dist_eq_norm, show z-y = r⁻¹ • (x-y) from add_sub_cancel_right _ _, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm]
    exact inv_mul_cancel₀ hr.ne'
  have he := hf z y r (1-r) hr.le (sub_nonneg.mpr (le_of_not_ge h)) (by ring)
  rw [e, d] at he
  change f x - f y ≤ (2*B + 1) * r
  nlinarith [mul_le_mul_of_nonneg_left (ub z) hr.le, mul_le_mul_of_nonneg_left (lb y) hr.le]

lemma Semi.dist_bound {f : Plane → ℝ} {B : ℝ} (hf : Semi f) (hb : ∀ x, |f x| ≤ B)
    (x y : Plane) : dist (f x) (f y) ≤ (2*B + 1) * dist x y := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hf.one_sided hb x y, by simpa [dist_comm] using hf.one_sided hb y x⟩

lemma Semi.continuous {f : Plane → ℝ} {B : ℝ} (hf : Semi f) (hb : ∀ x, |f x| ≤ B) :
    Continuous f := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨2*B + 1, by positivity⟩) (hf.dist_bound hb)).continuous

end Milton.P7
