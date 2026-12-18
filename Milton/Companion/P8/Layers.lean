import Milton.Defs.P8

/-!
Problem 8, layers at infinite contrast. The positive law D
is the solid stiffness for a void and the solid compliance for rigidity.
The regular approximating cells in joint may use varying fractions.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set

/-- Every interior-fraction cell admits a response. Its tensor is
nonnegative and bounded above for one moment common to all loads. -/
def Lemma83 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (p : Phase) (D : Tensor d), pd D →
    ∀ c : Cell d, 0 < c.frac → c.frac < 1 →
      (∃ T, response c p D T) ∧
      ∀ T, response c p D T → bound p D c.frac T

/-- A physical layer at infinite contrast. Both children may be
singular. The self-adjoint tensor is determined by its values on all
loads and the minimum is attained over the physical jump space. -/
def Lemma85 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (p : Phase) (D : Tensor d), pd D →
    ∀ (a b : ℝ) (A B : Tensor d), A ∈ joint p D a → B ∈ joint p D b →
    ∀ (n : X d) (t : ℝ), unitNormal n → 0 < t → t < 1 →
      (∀ j ∈ jump p n, A j = 0 → B j = 0 → j = 0) →
      ∃ U ∈ joint p D (t*a + (1-t)*b), selfAdj U ∧
        ∀ F, IsLeast {r | ∃ j ∈ jump p n, r =
          t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j)} (quad U F)

/-- The interior sections of the joint closure coincide with the full
positive semidefinite block test, including singular responses. -/
def Proposition88 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (p : Phase) (D : Tensor d), pd D →
    ∀ f : ℝ, 0 < f → f < 1 → ∀ T, T ∈ joint p D f ↔ test p D f T

end Milton.P8
