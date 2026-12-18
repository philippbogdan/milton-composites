import Milton.P4.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Polynomial order at the origin in a parameter and three coordinates

A term of order at least n can be written as a finite sum of monomials
whose total degrees are at least n. The parameter counts toward the total
degree but is held fixed when differentiating. For the second derivative
along the first coordinate we construct a polynomial right inverse.
-/

noncomputable section
namespace Milton.P4.Patch

open scoped ContDiff

abbrev Poly := ℝ → Vec → ℝ

def partialD (i : Fin 3) (f : Poly) : Poly :=
  fun δ x => fderiv ℝ (f δ) x (Pi.single i 1)

def term (a : ℝ) (d i j k : ℕ) : Poly :=
  fun δ x => a * δ^d * (x 0)^i * (x 1)^j * (x 2)^k

inductive Vanish (n : ℕ) : Poly → Prop
  | empty : Vanish n (fun _ _ => 0)
  | monomial (a : ℝ) (d i j k : ℕ) (h : n ≤ d+i+j+k) :
      Vanish n (term a d i j k)
  | add {f g} (hf : Vanish n f) (hg : Vanish n g) :
      Vanish n (fun δ x => f δ x + g δ x)

namespace Vanish

variable {f g : Poly} {n m : ℕ}

theorem zero (n : ℕ) : Vanish n (fun _ _ => (0:ℝ)) := .empty

theorem const (a : ℝ) : Vanish 0 (fun _ _ => a) := by
  convert monomial (n := 0) a 0 0 0 0 le_rfl using 1; funext δ x; simp [term]

theorem delta : Vanish 1 (fun δ _ => δ) := by
  convert monomial (n := 1) 1 1 0 0 0 le_rfl using 1; funext δ x; simp [term]

theorem coord (i : Fin 3) : Vanish 1 (fun _ x => x i) := by
  fin_cases i
  · convert monomial (n := 1) 1 0 1 0 0 le_rfl using 1; funext δ x; simp [term]
  · convert monomial (n := 1) 1 0 0 1 0 le_rfl using 1; funext δ x; simp [term]
  · convert monomial (n := 1) 1 0 0 0 1 le_rfl using 1; funext δ x; simp [term]

theorem lower (h : Vanish n f) (h' : m ≤ n) : Vanish m f := by
  induction h with
  | empty => exact zero _
  | monomial a d i j k h => exact monomial a d i j k (h'.trans h)
  | add _ _ ih ig => exact ih.add ig

theorem mul (hf : Vanish n f) (hg : Vanish m g) :
    Vanish (n+m) (fun δ x => f δ x * g δ x) := by
  induction hf with
  | empty => simpa using zero (n+m)
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | monomial a d i j k h =>
    induction hg with
    | empty => simpa using zero (n+m)
    | add _ _ ih ig => simpa only [mul_add] using ih.add ig
    | monomial b e l r s h' =>
      convert monomial (n := n+m) (a*b) (d+e) (i+l) (j+r) (k+s) (by omega) using 1
      funext δ x
      simp only [term, pow_add]
      ring

theorem neg (hf : Vanish n f) : Vanish n (fun δ x => - f δ x) := by
  simpa using hf.mul (const (-1))

theorem sub (hf : Vanish n f) (hg : Vanish n g) :
    Vanish n (fun δ x => f δ x - g δ x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Vanish n f) (k : ℕ) :
    Vanish (n*k) (fun δ x => (f δ x)^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf

theorem smooth (hf : Vanish n f) (δ : ℝ) : ContDiff ℝ ∞ (f δ) := by
  induction hf with
  | empty => exact contDiff_const
  | add _ _ ih ig => exact ih.add ig
  | monomial _ _ _ _ _ _ => unfold term; fun_prop

theorem bound (hf : Vanish n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (x : Vec), |δ| + ‖x‖ ≤ 1 →
      |f δ x| ≤ C * (|δ| + ‖x‖)^n := by
  induction hf with
  | empty => exact ⟨1, one_pos, fun _ _ _ => by rw [abs_zero]; positivity⟩
  | @add f g _ _ ih ig =>
    obtain ⟨C,hC,hf⟩ := ih
    obtain ⟨D,hD,hg⟩ := ig
    refine ⟨C+D, add_pos hC hD, fun δ x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf δ x hx) (hg δ x hx))
  | monomial a d i j k hn =>
    refine ⟨|a|+1, by positivity, fun δ x hx => ?_⟩
    let r := |δ| + ‖x‖
    have hr : 0 ≤ r := by unfold r; positivity
    have hcoord (l : Fin 3) : |x l| ≤ r := by
      have h : |x l| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x l
      exact h.trans (le_add_of_nonneg_left (abs_nonneg _))
    have hd : |δ|^d ≤ r^d :=
      pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) _
    simp only [term, abs_mul, abs_pow]
    calc
      _ ≤ (|a|+1) * r^d * r^i * r^j * r^k := by
        gcongr
        · exact le_add_of_nonneg_right zero_le_one
        · exact hcoord 0
        · exact hcoord 1
        · exact hcoord 2
      _ = (|a|+1) * r^(d+i+j+k) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hx hn) (by positivity)

theorem centered (hf : Vanish n f) : Vanish 1 (fun δ x => f δ x - f 0 0) := by
  induction hf with
  | empty => simpa using zero 1
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext δ x
    ring
  | monomial a d i j k _ =>
    by_cases h : d+i+j+k = 0
    · have hd : d = 0 := by omega
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      simpa [term, hd, hi, hj, hk] using zero 1
    have h1 : Vanish 1 (term a d i j k) := monomial a d i j k (by omega)
    obtain ⟨_, _, hb⟩ := h1.bound
    have hz := hb 0 0 (by simp)
    simp only [abs_zero, norm_zero, zero_add, pow_one, mul_zero, abs_nonpos_iff] at hz
    simpa only [hz, sub_zero] using h1

theorem partial_add (hf : Vanish n f) (hg : Vanish m g) (i : Fin 3) :
    partialD i (fun δ x => f δ x + g δ x) =
      (fun δ x => partialD i f δ x + partialD i g δ x) := by
  funext δ x
  have hf' := (hf.smooth δ).differentiable (by simp) x
  have hg' := (hg.smooth δ).differentiable (by simp) x
  simp only [partialD, fderiv_fun_add hf' hg', add_apply]

private theorem partial_empty (i : Fin 3) :
    partialD i (fun _ _ => 0) = (fun _ _ => 0) := by
  funext δ x
  simp [partialD]

private theorem partial_term (a : ℝ) (d i j k : ℕ) :
    partialD 0 (term a d i j k) = term (a*i) d (i-1) j k ∧
    partialD 1 (term a d i j k) = term (a*j) d i (j-1) k ∧
    partialD 2 (term a d i j k) = term (a*k) d i j (k-1) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext δ x
    have hp (l : Fin 3) : HasFDerivAt (fun y : Vec => y l)
        (ContinuousLinearMap.proj l : Vec →L[ℝ] ℝ) x :=
      (ContinuousLinearMap.proj l : Vec →L[ℝ] ℝ).hasFDerivAt
    have ht := (((hasFDerivAt_const (𝕜 := ℝ) (a*δ^d) x).fun_mul ((hp 0).pow i)).fun_mul
      ((hp 1).pow j)).fun_mul ((hp 2).pow k)
    unfold partialD term
    rw [ht.fderiv]
    norm_num [Pi.single_apply, nsmul_eq_mul]
    ring

theorem deriv (hf : Vanish n f) (i : Fin 3) : Vanish (n-1) (partialD i f) := by
  induction hf with
  | empty => rw [partial_empty]; exact zero _
  | add hl hr il ir => rw [partial_add hl hr]; exact il.add ir
  | monomial a d e j k h =>
    obtain ⟨h₀,h₁,h₂⟩ := partial_term a d e j k
    fin_cases i
    · change Vanish (n-1) (partialD 0 (term a d e j k))
      rw [h₀]
      exact monomial _ _ _ _ _ (by omega)
    · change Vanish (n-1) (partialD 1 (term a d e j k))
      rw [h₁]
      exact monomial _ _ _ _ _ (by omega)
    · change Vanish (n-1) (partialD 2 (term a d e j k))
      rw [h₂]
      exact monomial _ _ _ _ _ (by omega)

theorem primitive (hf : Vanish n f) :
    ∃ g : Poly, Vanish (n+2) g ∧ partialD 0 (partialD 0 g) = f := by
  induction hf with
  | empty =>
    exact ⟨_, zero _, by rw [partial_empty, partial_empty]⟩
  | add hl hr il ir =>
    obtain ⟨u, hu, eu⟩ := il
    obtain ⟨v, hv, ev⟩ := ir
    exact ⟨_, hu.add hv, by rw [partial_add hu hv, partial_add (hu.deriv 0) (hv.deriv 0),
      eu, ev]⟩
  | monomial a d i j k h =>
    let b := a / (((i:ℝ)+2) * ((i:ℝ)+1))
    have he : b * ((i+2:ℕ):ℝ) * ((i+1:ℕ):ℝ) = a := by
      unfold b
      push_cast
      field_simp
    refine ⟨term b d (i+2) j k, monomial _ _ _ _ _ (by omega), ?_⟩
    rw [(partial_term _ _ _ _ _).1]
    change partialD 0 (term _ d (i+1) j k) = _
    rw [(partial_term _ _ _ _ _).1, he]
    rfl

end Vanish
end Milton.P4.Patch
