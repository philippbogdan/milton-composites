import Milton.P9.BarsOn

/-! A prescribed inner cube in lattice coordinates. The parameter η
is the width removed at each face, measured in units of the period. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set

def Core {d : ℕ} (L : Lattice d) (η : ℝ) : Set (X d) :=
  L '' {x : X d | ∀ i, η < x i ∧ x i < 1-η}

end Milton.P9
