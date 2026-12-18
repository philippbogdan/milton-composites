import Milton.Defs.P8

/-!
Problem 8 targets. Theorem81 includes conclusions beyond the equivalence.
Answer is the two-branch isotropic-solid question.
The open analytical statements are propositions, not axioms.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ}

/-- The full tensor closure at one prescribed solid fraction. -/
def tensorTest (p : Phase) (D : Tensor d) (f : ℝ) : Prop :=
  (∀ T, T ∈ exactClosure p D f ↔ test p D f T) ∧
  (∀ L, fixedClosure p D f L = exactClosure p D f)

/-- At pure fractions 0 and 1 the response is unique on every lattice. -/
def endpoints (p : Phase) (D : Tensor d) : Prop :=
  cellTensors p D 0 = {0} ∧ cellTensors p D 1 = {D} ∧
  ∀ L, fixedClosure p D 0 L = {0} ∧ fixedClosure p D 1 L = {D}

/-- Milton (2020) p. 14, Problem 8. C is the elastic stiffness.
T represents stiffness with void and compliance with rigidity. -/
def Answer : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (κ μ : ℝ), 0 < κ → 0 < μ →
    ∀ C : Tensor d, isotropic C κ μ → ∀ p : Phase,
      let D := material p C
      endpoints p D ∧ ∀ f : ℝ, 0 < f → f < 1 → tensorTest p D f

/-- The ideal sequence of layer operations gives the upper response.
Require membership both in the joint physical closure and in the
exact-fraction closure on every prescribed lattice. -/
def layerConclusion (p : Phase) (D : Tensor d) (f : ℝ) : Prop :=
  ∀ R M, root D R → M ∈ moments p R →
    let B := upper R f M
    Layers p D f B ∧ B ∈ joint p D f ∧ ∀ L, B ∈ fixedClosure p D f L

/-- Strict upper inequality permits a single cell, including singular T.
With void one can require a closed solid and finite boundary measure. -/
def strictConclusion (p : Phase) (D : Tensor d) (f : ℝ) : Prop :=
  ∀ T, strictBound p D f T → ∃ c : Cell d,
    c.frac = f ∧ response c p D T ∧ (p = .void → finiteInterface c)

/-- The closure theorem, including its assertions beyond the equivalence. -/
def Theorem81 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ C : Tensor d, pd C → ∀ p : Phase,
    let D := material p C
    endpoints p D ∧ ∀ f : ℝ, 0 < f → f < 1 →
      tensorTest p D f ∧ (∀ T, test p D f T ↔ bound p D f T) ∧
      IsCompact (exactClosure p D f) ∧ Convex ℝ (exactClosure p D f) ∧
      layerConclusion p D f ∧ strictConclusion p D f

/-- The release of one load, including the joint limit at f = 1. -/
def Lemma87 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ C : Tensor d, pd C → ∀ p : Phase,
    let D := material p C
    ∀ (f : ℝ) (A : Tensor d), pd A → A ∈ joint p D f →
      ∀ e : V d, ‖e‖ = 1 → short A e ∈ joint p D f

/-- Negative response admitted by the block alone, rejected by the full
test and by the actual cell closure. D can be any positive definite
stiffness or compliance. -/
def Regression : Prop :=
  ∀ d : ℕ, dimOK d → ∀ p : Phase, ∀ D : Tensor d, pd D →
    ∀ f : ℝ, 0 < f → f < 1 →
      oldTest p D f (-D) ∧ ¬ test p D f (-D) ∧
      ¬ bound p D f (-D) ∧ (-D) ∉ exactClosure p D f ∧ (-D) ∉ joint p D f

end Milton.P8
