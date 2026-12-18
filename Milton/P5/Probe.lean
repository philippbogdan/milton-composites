import Milton.Defs.Transport

/-!
Real positive tests for the four rectangles. The common off-diagonal entry
is s. The true phase has one extra rank-one term of size t in direction v.
-/
noncomputable section
namespace Milton.P5
open Milton.Transport

abbrev V := Fin 2 → ℝ

def shear (s : ℝ) (e : V) : ℝ := e 0 ^ 2 + e 1 ^ 2 + 2 * s * e 0 * e 1

def probe (s t : ℝ) (v : V) (b : Bool) (F : X 2 1) : ℝ :=
  shear s (F 0) + if b then t * (v 0 * F 0 0 + v 1 * F 0 1)^2 else 0

def q (n : V) : ℝ := 2 * n 0 * n 1

def m (s : ℝ) (v n : V) : ℝ :=
  (v 0 * n 0 + v 1 * n 1)^2 / (1 + s * q n)

end Milton.P5
