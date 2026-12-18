import Milton.Defs.Planar
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
The two loads and the offset in the common comparison for Problems 1 and 2.
The active entries are the first derivative of the first potential
and the second derivative of the second potential.
-/
noncomputable section
namespace Milton.Planar
open Milton.Transport

def a : ℝ := 1/2 - 69*t/100
def b : ℝ := 1/2 - 7*t/300

def active (x y : ℝ) : X 2 2 := ![![x, 0], ![0, y]]

def u : X 2 2 := active a b
def v : X 2 2 := active (1/2) (-1/2)
def pStar : X 2 2 := (1 - t*f₀) • v

def k : ℝ := 9*t^3/2500 - 2*t*(a*b + 1/4)
def c₀ : ℝ := a^2 + b^2 - 1/2 - 9*t^3/7500

end Milton.Planar
