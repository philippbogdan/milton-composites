import Milton.P9.Bars
import Milton.Common.Diagonal

/-! The two planar subspaces for which the bar construction is needed.
The first is normal to a unit diagonal strain and the second is spanned
by a stress with the two required nondegeneracy properties. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds
open scoped InnerProductSpace

def PlaneDiagonal : Prop :=
  ∀ x : X 2, (∀ i, |x i| ≤ 1) → ‖diagV x‖ = 1 →
    BarsAvailable (Submodule.span ℝ {diagV x})ᗮ

def PlaneLine : Prop :=
  ∀ S : V 2, (∀ i, S.val (i,i) ≠ 0 ∧ S.val (i,i) + S.val (0,1) ≠ 0) →
    BarsAvailable (Submodule.span ℝ {S})

end Milton.P9
