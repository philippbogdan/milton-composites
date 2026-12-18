import Milton.P11.Sector
import Milton.P11.Airy

/-! Exact stresses of the three sector polynomials in physical coordinates. -/
noncomputable section
namespace Milton.P11.Interior
open Milton.Elastic
open scoped ContDiff

private def poly (a b c : ℝ) (z : X 2) :=
  (-3/4) * horiz z ^ 2 + (1/4) * vert z ^ 2 +
    a * horiz z ^ 4 + b * horiz z ^ 3 * vert z + c * vert z ^ 4

private theorem pow_partial {f : X 2 → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (j : Fin 2) (z : X 2) :
    partialX j (fun x => f x ^ n) z = (n:ℝ) * f z ^ (n-1) * partialX j f z := by
  unfold partialX
  rw [fderiv_fun_pow n (hf.differentiable (by simp) z)]
  simp [nsmul_eq_mul]

@[fun_prop] private theorem horiz_smooth : ContDiff ℝ ∞ horiz := by
  unfold horiz
  fun_prop

@[fun_prop] private theorem vert_smooth : ContDiff ℝ ∞ vert := by
  unfold vert
  fun_prop

private theorem dx (a b c : ℝ) :
    partialX 0 (poly a b c) = fun z =>
      (-3/2) * horiz z + (4*a) * horiz z ^ 3 + (3*b) * horiz z ^ 2 * vert z := by
  funext z
  unfold poly
  simp (disch := fun_prop) only [partialX_add,partialX_mul,partialX_const,pow_partial,
    horiz_partial,vert_partial]
  norm_num
  ring

private theorem dy (a b c : ℝ) :
    partialX 1 (poly a b c) = fun z =>
      Real.sqrt 3 * ((1/2) * vert z + b * horiz z ^ 3 + (4*c) * vert z ^ 3) := by
  funext z
  unfold poly
  simp (disch := fun_prop) only [partialX_add,partialX_mul,partialX_const,pow_partial,
    horiz_partial,vert_partial]
  norm_num
  ring

private theorem dxx (a b c : ℝ) (z : X 2) :
    partialX 0 (partialX 0 (poly a b c)) z =
      -3/2 + 12*a * horiz z ^ 2 + 6*b * horiz z * vert z := by
  rw [dx]
  simp (disch := fun_prop) only [partialX_add,partialX_mul,partialX_const,pow_partial,
    horiz_partial,vert_partial]
  norm_num
  ring

private theorem dxy (a b c : ℝ) (z : X 2) :
    partialX 0 (partialX 1 (poly a b c)) z =
      Real.sqrt 3 * (3*b * horiz z ^ 2) := by
  rw [dy]
  simp (disch := fun_prop) only [partialX_add,partialX_mul,partialX_const,pow_partial,
    horiz_partial,vert_partial]
  norm_num
  ring

private theorem dyy (a b c : ℝ) (z : X 2) :
    partialX 1 (partialX 1 (poly a b c)) z = 3/2 + 36*c * vert z ^ 2 := by
  rw [dy]
  simp (disch := fun_prop) only [partialX_add,partialX_mul,partialX_const,pow_partial,
    horiz_partial,vert_partial]
  norm_num
  ring_nf
  rw [sqrt3_sq]
  ring

private theorem poly_charge (a b c : ℝ) (z : X 2) :
    charge (airy (poly a b c) z) =
      (3/2 + 36*c*vert z^2 - (-3/2 + 12*a*horiz z^2 + 6*b*horiz z*vert z))^2/2 +
      6*(3*b*horiz z^2)^2 := by
  rw [charge_eq, airy, m2_00, m2_01, m2_11, dxx, dxy, dyy, neg_sq, mul_pow, sqrt3_sq]
  ring

theorem sector_charge (z : X 2) :
    charge (airy (fun x => macroQuad 0 x + sector z x) z) = idealCost z := by
  have hA : (fun x => macroQuad 0 x + sectorA x) = poly (1/8) 0 (1/24) := by
    funext x
    unfold sectorA poly
    ring
  have hB (s : ℝ) : (fun x => macroQuad 0 x + sectorB s x) = poly (-1/16) (s/4) (-1/48) := by
    funext x
    unfold sectorB poly
    ring
  change _ = if |vert z| ≤ |horiz z| then (9/8) * (2-|horiz z|^2+|vert z|^2)^2
    else (9/32) * (4+|horiz z|^2-2*|horiz z| * |vert z|-|vert z|^2)^2 + (27/8)*|horiz z|^4
  unfold sector
  split
  · rw [hA, poly_charge, sq_abs, sq_abs]
    ring
  · rw [sq_abs, sq_abs, show |horiz z|^4 = horiz z^4 by
        rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul],
      mul_assoc 2, ← abs_mul]
    split
    · rename_i h
      rw [hB, poly_charge, abs_of_nonneg h]
      ring
    · rename_i h
      rw [hB, poly_charge, abs_of_neg (lt_of_not_ge h)]
      ring

end Milton.P11.Interior
