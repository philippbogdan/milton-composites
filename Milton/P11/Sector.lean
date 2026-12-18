import Milton.P11.Ideal

/-! The piece of the ideal periodic correction active at a given point. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic

def sectorA (z : X 2) :=
  let x := horiz z
  let y := vert z
  (-36*x^2 + 12*y^2 + 6*x^4 + 2*y^4)/48 - macroQuad 0 z

def sectorB (a : ℝ) (z : X 2) :=
  let x := horiz z
  let y := vert z
  (-36*x^2 + 12*y^2 - 3*x^4 + 12*a*x^3*y - y^4)/48 - macroQuad 0 z

def sector (z : X 2) : X 2 → ℝ :=
  if |vert z| ≤ |horiz z| then sectorA
  else if 0 ≤ horiz z * vert z then sectorB 1 else sectorB (-1)

end Milton.P11
