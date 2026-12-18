import Milton.P4.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A polynomial profile with compatible opposite faces

The transverse height is below two thirds. The first coordinate is
normalized by integrating a nonnegative polynomial of average one.
-/

noncomputable section
namespace Milton.P4.Patch.Profile

open scoped ContDiff

def a : ℝ := 13/20
def c : ℝ := 1/10^20
def r : ℝ := 1/10^9

def V (y : ℝ) := (1 - (1-y^2)^5) / 10
def V' (y : ℝ) := y * (1-y^2)^4
def V'' (y : ℝ) := (1-y^2)^3 * (1-9*y^2)

def R (x : ℝ) := (676039/413895) * (
  11/6*x^6 - 165/28*x^8 + 11*x^10 - 14*x^12 + 165/13*x^14 -
  33/4*x^16 + 385/102*x^18 - 22/19*x^20 + 3/14*x^22 - 5/276*x^24)

def R' (x : ℝ) := (676039/413895) * (
  11*x^5 - 330/7*x^7 + 110*x^9 - 168*x^11 + 2310/13*x^13 -
  132*x^15 + 1155/17*x^17 - 440/19*x^19 + 33/7*x^21 - 10/23*x^23)

def R'' (x : ℝ) := (676039/413895) * (1 - (1-x^2)^10 * (1+10*x^2))

def v (k x : ℝ) := k * x * (1-x^4)^3
def v' (k x : ℝ) := k * (1-x^4)^2 * (1-13*x^4)
def v'' (k x : ℝ) := k * x^3 * (1-x^4) * (-60+156*x^4)

def d (x : ℝ) := c^2 * x^6 * (4-3*x^2)
def d' (x : ℝ) := 24 * c^2 * x^5 * (1-x^2)
def d'' (x : ℝ) := 24 * c^2 * x^4 * (5-7*x^2)

def H (s : ℝ) := s+s^2+s^3
def H' (s : ℝ) := 1+2*s+3*s^2
def H'' (s : ℝ) := 2+6*s

def A (k x : ℝ) := a + (1+a) * H (v k x) - d x
def A' (k x : ℝ) := (1+a) * H' (v k x) * v' k x - d' x
def A'' (k x : ℝ) :=
  (1+a) * (H'' (v k x) * (v' k x)^2 + H' (v k x) * v'' k x) - d'' x

def potential (z : Vec) :=
  R (z 0) - (z 0)^2/2 + A c (z 0) * V (z 1) + A (-c) (z 0) * V (z 2)

theorem V_deriv (y : ℝ) : HasDerivAt V (V' y) y := by
  have h := hasDerivAt_id' y
  unfold V V'
  convert (((((h.pow 2).const_sub 1).pow 5).const_sub 1).div_const 10) using 1
  simp only [Pi.pow_apply]
  ring

theorem V'_deriv (y : ℝ) : HasDerivAt V' (V'' y) y := by
  have h := hasDerivAt_id' y
  unfold V' V''
  convert h.mul (((h.pow 2).const_sub 1).pow 4) using 1
  simp only [Pi.pow_apply]
  ring

theorem R_deriv (x : ℝ) : HasDerivAt R (R' x) x := by
  have h (a : ℝ) (n : ℕ) := ((hasDerivAt_id' x).pow n).const_mul a
  unfold R R'
  convert (((((((((((h (11/6) 6).sub (h (165/28) 8)).add (h 11 10)).sub (h 14 12)).add
    (h (165/13) 14)).sub (h (33/4) 16)).add (h (385/102) 18)).sub (h (22/19) 20)).add
    (h (3/14) 22)).sub (h (5/276) 24)).const_mul (676039/413895)) using 1
  norm_num
  ring

theorem R'_deriv (x : ℝ) : HasDerivAt R' (R'' x) x := by
  have h (a : ℝ) (n : ℕ) := ((hasDerivAt_id' x).pow n).const_mul a
  unfold R' R''
  convert (((((((((((h 11 5).sub (h (330/7) 7)).add (h 110 9)).sub (h 168 11)).add
    (h (2310/13) 13)).sub (h 132 15)).add (h (1155/17) 17)).sub (h (440/19) 19)).add
    (h (33/7) 21)).sub (h (10/23) 23)).const_mul (676039/413895)) using 1
  norm_num
  ring

theorem v_deriv (k x : ℝ) : HasDerivAt (v k) (v' k x) x := by
  have h := hasDerivAt_id' x
  unfold v v'
  convert (h.const_mul k).mul (((h.pow 4).const_sub 1).pow 3) using 1
  simp only [Pi.pow_apply]
  ring

theorem v'_deriv (k x : ℝ) : HasDerivAt (v' k) (v'' k x) x := by
  have h := (hasDerivAt_id' x).pow 4
  unfold v' v''
  convert (((h.const_sub 1).pow 2).const_mul k).mul ((h.const_mul 13).const_sub 1) using 1
  simp only [Pi.pow_apply]
  ring

theorem d_deriv (x : ℝ) : HasDerivAt d (d' x) x := by
  have h := hasDerivAt_id' x
  unfold d d'
  convert ((h.pow 6).const_mul (c^2)).mul (((h.pow 2).const_mul 3).const_sub 4) using 1
  simp only [Pi.pow_apply]
  ring

theorem d'_deriv (x : ℝ) : HasDerivAt d' (d'' x) x := by
  have h := hasDerivAt_id' x
  unfold d' d''
  convert ((h.pow 5).const_mul (24*c^2)).mul ((h.pow 2).const_sub 1) using 1
  simp only [Pi.pow_apply]
  ring

theorem H_deriv (s : ℝ) : HasDerivAt H (H' s) s := by
  have h := hasDerivAt_id' s
  unfold H H'
  convert (h.add (h.pow 2)).add (h.pow 3) using 1
  ring

theorem H'_deriv (s : ℝ) : HasDerivAt H' (H'' s) s := by
  have h := hasDerivAt_id' s
  unfold H' H''
  convert ((h.const_mul 2).const_add 1).add ((h.pow 2).const_mul 3) using 1
  ring

theorem A_deriv (k x : ℝ) : HasDerivAt (A k) (A' k x) x := by
  have h := (H_deriv (v k x)).comp x (v_deriv k x)
  unfold A A'
  convert ((h.const_mul (1+a)).const_add a).sub (d_deriv x) using 1
  · rfl
  ring

theorem A'_deriv (k x : ℝ) : HasDerivAt (A' k) (A'' k x) x := by
  have h := (H'_deriv (v k x)).comp x (v_deriv k x)
  unfold A' A''
  convert ((h.const_mul (1+a)).mul (v'_deriv k x)).sub (d'_deriv x) using 1
  · rfl
  simp only [Function.comp_apply]
  ring

theorem potential_smooth : ContDiff ℝ ∞ potential := by
  unfold potential A H v d R V
  fun_prop

end Milton.P4.Patch.Profile
