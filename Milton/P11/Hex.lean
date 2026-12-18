import Milton.P11.Orbit

/-! The hexagonal fundamental domain and the deviatoric energy
density of the ideal uninclined stress. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic

def hex : Set (X 2) :=
  {x | |x 0| ≤ 1 ∧ |x 0| + |Real.sqrt 3 * x 1| ≤ 2}

def idealCost (z : X 2) : ℝ :=
  let x := |z 0|
  let y := |Real.sqrt 3 * z 1|
  if y ≤ x then (9/8)*(2-x^2+y^2)^2
  else (9/32)*(4+x^2-2*x*y-y^2)^2 + (27/8)*x^4

end Milton.P11
