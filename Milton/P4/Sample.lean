import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
Finite binary probabilities on terminal labels. Inserting an intermediate
mixture at a split will require no choice of parameterization of paths.
-/
noncomputable section
namespace Milton.P4

/-- Left child has share θ. The validity condition below also allows endpoints. -/
inductive Sample (α : Type) where
  | atom (x : α)
  | mix (θ : ℝ) (l r : Sample α)

namespace Sample
variable {α V W : Type}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def Valid : Sample α → Prop
  | atom _ => True
  | mix θ l r => 0 ≤ θ ∧ θ ≤ 1 ∧ l.Valid ∧ r.Valid

def E : Sample α → (α → V) → V
  | atom x, f => f x
  | mix θ l r, f => θ • l.E f + (1-θ) • r.E f

theorem E_mix (l r : Sample α) (θ : ℝ) (f : α → ℝ) :
    (mix θ l r).E f = θ * l.E f + (1-θ) * r.E f := rfl

@[simp] theorem E_zero (s : Sample α) : s.E (fun _ => (0:V)) = 0 := by
  induction s <;> simp [E, *]

@[simp] theorem E_const (s : Sample α) (v : V) : s.E (fun _ => v) = v := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => rw [E, il, ir, ← add_smul, add_sub_cancel, one_smul]

theorem E_add (s : Sample α) (f g : α → V) :
    s.E (fun i => f i + g i) = s.E f + s.E g := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => simp only [E, il, ir, smul_add]; abel

theorem E_sub (s : Sample α) (f g : α → V) :
    s.E (fun i => f i - g i) = s.E f - s.E g := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => simp only [E, il, ir, smul_sub]; abel

theorem E_neg (s : Sample α) (f : α → V) :
    s.E (fun i => -f i) = -s.E f := by
  induction s <;> simp [E, *, smul_neg, add_comm]

theorem E_smul (s : Sample α) (c : ℝ) (f : α → V) :
    s.E (fun i => c • f i) = c • s.E f := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => simp only [E, il, ir, smul_add]; module

theorem E_mul (s : Sample α) (c : ℝ) (f : α → ℝ) :
    s.E (fun i => c * f i) = c * s.E f := s.E_smul c f

theorem E_mul_right (s : Sample α) (f : α → ℝ) (c : ℝ) :
    s.E (fun i => f i * c) = s.E f * c := by
  simpa only [mul_comm c] using s.E_mul c f

theorem E_apply (s : Sample α) (f : α → V) (L : V → W)
    (ha : ∀ u v, L (u+v) = L u + L v)
    (hs : ∀ (c : ℝ) u, L (c • u) = c • L u) :
    s.E (fun i => L (f i)) = L (s.E f) := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => rw [E, E, il, ir, ha, hs, hs]

theorem E_smul_right (s : Sample α) (f : α → ℝ) (v : V) :
    s.E (fun i => f i • v) = s.E f • v :=
  s.E_apply f (fun c => c • v) (fun a b => add_smul a b v)
    (fun c a => mul_smul c a v)

theorem E_sum {ι : Type} (s : Sample α) (I : Finset ι) (f : α → ι → V) :
    s.E (fun i => ∑ j ∈ I, f i j) = ∑ j ∈ I, s.E (fun i => f i j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => simp only [Finset.sum_insert ha, E_add, ih]

variable {s : Sample α}

theorem Valid.mono (hs : s.Valid) {f g : α → ℝ}
    (h : ∀ i, f i ≤ g i) : s.E f ≤ s.E g := by
  induction s with
  | atom x => exact h x
  | mix θ l r il ir =>
    rw [E_mix, E_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (il hs.2.2.1) hs.1)
      (mul_le_mul_of_nonneg_left (ir hs.2.2.2) (sub_nonneg.mpr hs.2.1))

theorem Valid.nonneg (hs : s.Valid) {f : α → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ s.E f := by
  simpa only [E_zero] using hs.mono (f := fun _ => 0) h

theorem Valid.norm_E_le {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : s.Valid) (f : α → V) : ‖s.E f‖ ≤ s.E (fun i => ‖f i‖) := by
  induction s with
  | atom => exact le_rfl
  | mix θ l r il ir =>
    rw [E, E_mix]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
      abs_of_nonneg (sub_nonneg.mpr hs.2.1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (il hs.2.2.1) hs.1)
      (mul_le_mul_of_nonneg_left (ir hs.2.2.2) (sub_nonneg.mpr hs.2.1))

theorem Valid.sq_E_le (hs : s.Valid) (f : α → ℝ) :
    (s.E f)^2 ≤ s.E (fun i => (f i)^2) := by
  have h := hs.nonneg (f := fun i => f i ^ 2 - 2 * s.E f * f i + (s.E f)^2)
    (fun i => by nlinarith [sq_nonneg (f i - s.E f)])
  rw [E_add, E_sub, E_mul, E_const] at h
  linarith

theorem Valid.norm_sq_E_le {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : s.Valid) (f : α → V) : ‖s.E f‖^2 ≤ s.E (fun i => ‖f i‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (hs.norm_E_le f) 2).trans (hs.sq_E_le _)

theorem Valid.cauchy (hs : s.Valid) (f g : α → ℝ) :
    (s.E (fun i => f i * g i))^2 ≤ s.E (fun i => f i ^ 2) * s.E (fun i => g i ^ 2) := by
  let a := s.E (fun i => f i ^ 2)
  let b := s.E (fun i => f i * g i)
  let c := s.E (fun i => g i ^ 2)
  have ha : 0 ≤ a := hs.nonneg (fun i => sq_nonneg _)
  have hc : 0 ≤ c := hs.nonneg (fun i => sq_nonneg _)
  have hq (x y : ℝ) : 0 ≤ x^2 * a - (2*x*y)*b + y^2*c := by
    have h := hs.nonneg (f := fun i => x^2 * f i ^ 2 - (2*x*y) * (f i*g i) + y^2 * g i^2)
      (fun i => by nlinarith [sq_nonneg (x * f i - y * g i)])
    rw [E_add, E_sub, E_mul, E_mul, E_mul] at h
    exact h
  change b^2 ≤ a*c
  rcases ha.eq_or_lt with h|h
  · rcases hc.eq_or_lt with h'|h'
    · have h1 := hq 1 1
      have h2 := hq 1 (-1)
      rw [← h, ← h'] at h1 h2 ⊢
      have : b = 0 := by linarith
      simp [this]
    · exact le_of_mul_le_mul_right (by nlinarith [hq c b]) h'
  · exact le_of_mul_le_mul_left (by nlinarith [hq b a]) h

end Sample
end Milton.P4
