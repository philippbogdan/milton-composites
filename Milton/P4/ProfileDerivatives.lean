import Milton.P4.Profile
import Milton.P4.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases

/-!
The exact Hessian of the polynomial background in the side-two
cube. The gradient agrees on every pair of opposite faces.
-/

noncomputable section
namespace Milton.P4.Patch.Profile

open Potential

private theorem coordD (i : Fin 3) (z : Vec) : HasFDerivAt (fun x : Vec => x i)
    (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ) z :=
  (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt

private theorem chain (i : Fin 3) (z : Vec) {f : ℝ → ℝ} {r : ℝ}
    (h : HasDerivAt f r (z i)) :
    HasFDerivAt (fun y : Vec => f (y i)) (r • (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ)) z :=
  h.comp_hasFDerivAt z (coordD i z)

theorem fderiv_potential (z w : Vec) :
    fderiv ℝ potential z w =
      (R' (z 0) - z 0 + A' c (z 0) * V (z 1) + A' (-c) (z 0) * V (z 2)) * w 0 +
      A c (z 0) * V' (z 1) * w 1 + A (-c) (z 0) * V' (z 2) * w 2 := by
  have dsq : HasDerivAt (fun x : ℝ => x^2/2) (z 0) (z 0) := by
    convert ((hasDerivAt_id' (z 0)).pow 2).div_const 2 using 1
    norm_num
  have h := (((chain 0 z (R_deriv _)).fun_sub (chain 0 z dsq)).fun_add
      ((chain 0 z (A_deriv c _)).fun_mul (chain 1 z (V_deriv _)))).fun_add
      ((chain 0 z (A_deriv (-c) _)).fun_mul (chain 2 z (V_deriv _)))
  unfold potential
  rw [h.fderiv]
  simp
  ring

private theorem col₀ (z w : Vec) :
    fderiv ℝ (fun x => fderiv ℝ potential x (Pi.single 0 1)) z w =
      (R'' (z 0) - 1 + A'' c (z 0) * V (z 1) + A'' (-c) (z 0) * V (z 2)) * w 0 +
      A' c (z 0) * V' (z 1) * w 1 + A' (-c) (z 0) * V' (z 2) * w 2 := by
  have h := (((chain 0 z (R'_deriv _)).fun_sub (coordD 0 z)).fun_add
      ((chain 0 z (A'_deriv c _)).fun_mul (chain 1 z (V_deriv _)))).fun_add
      ((chain 0 z (A'_deriv (-c) _)).fun_mul (chain 2 z (V_deriv _)))
  simp [fderiv_potential]
  rw [h.fderiv]
  simp
  ring

private theorem col₁ (z w : Vec) :
    fderiv ℝ (fun x => fderiv ℝ potential x (Pi.single 1 1)) z w =
      A' c (z 0) * V' (z 1) * w 0 + A c (z 0) * V'' (z 1) * w 1 := by
  have h := (chain 0 z (A_deriv c _)).fun_mul (chain 1 z (V'_deriv _))
  simp [fderiv_potential]
  rw [h.fderiv]
  simp
  ring

private theorem col₂ (z w : Vec) :
    fderiv ℝ (fun x => fderiv ℝ potential x (Pi.single 2 1)) z w =
      A' (-c) (z 0) * V' (z 2) * w 0 + A (-c) (z 0) * V'' (z 2) * w 2 := by
  have h := (chain 0 z (A_deriv (-c) _)).fun_mul (chain 2 z (V'_deriv _))
  simp [fderiv_potential]
  rw [h.fderiv]
  simp
  ring

theorem hess_potential (z : Vec) :
    1 + hess potential z =
      !![R'' (z 0) + A'' c (z 0) * V (z 1) + A'' (-c) (z 0) * V (z 2),
          A' c (z 0) * V' (z 1), A' (-c) (z 0) * V' (z 2);
         A' c (z 0) * V' (z 1), 1 + A c (z 0) * V'' (z 1), 0;
         A' (-c) (z 0) * V' (z 2), 0, 1 + A (-c) (z 0) * V'' (z 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hess, Matrix.one_apply, col₀, col₁, col₂, Pi.single_apply]
  ring

theorem match_potential : Match potential := by
  have hR : R' 1 = 1 := by norm_num [R']
  have hR' : R' (-1) = -1 := by norm_num [R']
  have hA (k : ℝ) : A k (-1) = A k 1 := by norm_num [A, v, d]
  have hA₁ (k : ℝ) : A' k 1 = 0 := by norm_num [A', v', d']
  have hA₂ (k : ℝ) : A' k (-1) = 0 := by norm_num [A', v', d']
  have hV : V (-1) = V 1 := by norm_num [V]
  have hV₁ : V' 1 = 0 := by norm_num [V']
  have hV₂ : V' (-1) = 0 := by norm_num [V']
  intro z _ i hi
  apply ContinuousLinearMap.ext
  intro w
  rw [fderiv_potential, fderiv_potential]
  fin_cases i
  · change z 0 = -1 at hi
    simp [hi, hR, hR', hA, hA₁, hA₂, Function.update]
  · change z 1 = -1 at hi
    simp [hi, hV, hV₁, hV₂, Function.update]
  · change z 2 = -1 at hi
    simp [hi, hV, hV₁, hV₂, Function.update]

end Milton.P4.Patch.Profile
