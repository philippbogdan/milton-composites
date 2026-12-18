import Milton.P4.Polynomial
import Milton.P4.ProfileDerivatives
import Milton.P4.Design

/-!
# The five local coefficients controlling the two determinants

The axial profile A agrees with its cubic part to order four. Taking
two derivatives gives the needed expansions for the axial and mixed
entries of the Hessian. All error terms are finite polynomials with
the indicated minimum total degree.
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Vanish

private theorem mono (i : Fin 3) (n d : ℕ) (b : ℝ) (h : n ≤ d) :
    Vanish n (fun _ x => b*(x i)^d) :=
  ((Vanish.const b).mul ((coord i).pow d)).lower (by omega)

private theorem lowR : Vanish 4 (fun _ z => R'' (z 0)) := by
  have h := (mono 0 4 4 55 le_rfl).add (mono 0 4 6 (-330) (by decide))
  have h := h.add (mono 0 4 8 990 (by decide))
  have h := h.add (mono 0 4 10 (-1848) (by decide))
  have h := h.add (mono 0 4 12 2310 (by decide))
  have h := h.add (mono 0 4 14 (-1980) (by decide))
  have h := h.add (mono 0 4 16 1155 (by decide))
  have h := h.add (mono 0 4 18 (-440) (by decide))
  have h := h.add (mono 0 4 20 99 (by decide))
  have h := h.add (mono 0 4 22 (-10) (by decide))
  convert (Vanish.const (676039/413895)).mul h using 1
  funext _ z; unfold R''; ring

private theorem lowV (i : Fin 3) : Vanish 4 (fun _ z => V (z i)-(z i)^2/2) := by
  have h := (mono i 4 4 (-1) le_rfl).add (mono i 4 6 1 (by decide))
  have h := h.add (mono i 4 8 (-1/2) (by decide))
  convert h.add (mono i 4 10 (1/10) (by decide)) using 1
  funext _ z; unfold V; ring

private theorem lowV' (i : Fin 3) : Vanish 3 (fun _ z => V' (z i)-z i) := by
  have h := (mono i 3 3 (-4) le_rfl).add (mono i 3 5 6 (by decide))
  have h := h.add (mono i 3 7 (-4) (by decide))
  convert h.add (mono i 3 9 1 (by decide)) using 1
  funext _ z; unfold V'; ring

private theorem lowV'' (i : Fin 3) : Vanish 3 (fun _ z => V'' (z i)-(1-12*(z i)^2)) := by
  have h := (mono i 3 4 30 (by decide)).add (mono i 3 6 (-28) (by decide))
  convert h.add (mono i 3 8 9 (by decide)) using 1
  funext _ z; unfold V''; ring

private def axial (k x : ℝ) := a+(1+a)*(k*x+k^2*x^2+k^3*x^3)
private def axial' (k x : ℝ) := (1+a)*(k+2*k^2*x+3*k^3*x^2)
private def axial'' (k x : ℝ) := (1+a)*(2*k^2+6*k^3*x)

private theorem lowv (k : ℝ) : Vanish 4 (fun _ z => v k (z 0)-k*z 0) := by
  have h := (mono 0 4 5 (-3*k) (by decide)).add (mono 0 4 9 (3*k) (by decide))
  convert h.add (mono 0 4 13 (-k) (by decide)) using 1
  funext _ z; unfold v; ring

private theorem lowA (k : ℝ) : Vanish 4 (fun _ z => A k (z 0)-axial k (z 0)) := by
  have hx : Vanish 0 (fun _ z => k*z 0) :=
    ((Vanish.const k).mul (coord 0)).lower (by decide)
  have hv : Vanish 0 (fun _ z => v k (z 0)) := by
    simpa only [sub_add_cancel] using ((lowv k).lower (m:=0) (by decide)).add hx
  have hc := (((((Vanish.const 1).add hv).add hx).add (hv.pow 2)).add
    (hv.mul hx)).add (hx.pow 2)
  have hd : Vanish 4 (fun _ z => d (z 0)) := by
    convert (mono 0 4 6 (4*c^2) (by decide)).add (mono 0 4 8 (-3*c^2) (by decide)) using 1
    funext _ z; unfold d; ring
  convert ((Vanish.const (1+a)).mul ((lowv k).mul hc)).sub hd using 1
  funext _ z
  unfold A H axial
  ring

private theorem diff_low {n : ℕ} {f g : ℝ → ℝ}
    (hf : Vanish n (fun _ z => f (z 0))) (hd : ∀ x, HasDerivAt f (g x) x) :
    Vanish (n-1) (fun _ z => g (z 0)) := by
  convert hf.deriv 0 using 1
  funext δ z
  have hp : HasFDerivAt (fun y : Vec => y 0) (ContinuousLinearMap.proj 0 : Vec →L[ℝ] ℝ) z :=
    (ContinuousLinearMap.proj 0 : Vec →L[ℝ] ℝ).hasFDerivAt
  have h := (hd (z 0)).comp_hasFDerivAt z hp
  change g (z 0) = fderiv ℝ (f ∘ fun y : Vec => y 0) z (Pi.single 0 1)
  rw [h.fderiv]
  simp

private theorem lowA' (k : ℝ) : Vanish 3 (fun _ z => A' k (z 0)-axial' k (z 0)) := by
  refine diff_low (f:=fun x => A k x-axial k x) (g:=fun x => A' k x-axial' k x) (lowA k) ?_
  intro x
  apply (A_deriv k x).fun_sub
  have h := hasDerivAt_id' x
  convert ((((h.const_mul k).add ((h.pow 2).const_mul (k^2))).add
    ((h.pow 3).const_mul (k^3))).const_mul (1+a)).const_add a using 1
  · rfl
  · unfold axial'; ring

private theorem lowA'' (k : ℝ) : Vanish 2 (fun _ z => A'' k (z 0)-axial'' k (z 0)) := by
  refine diff_low (f:=fun x => A' k x-axial' k x) (g:=fun x => A'' k x-axial'' k x) (lowA' k) ?_
  intro x
  apply (A'_deriv k x).fun_sub
  have h := hasDerivAt_id' x
  convert (((h.const_mul (2*k^2)).const_add k).add
    ((h.pow 2).const_mul (3*k^3))).const_mul (1+a) using 1
  · rfl
  · unfold axial''; ring

private theorem prod0 (k : ℝ) (i : Fin 3) :
    Vanish 4 (fun _ z => A'' k (z 0)*V (z i) - (1+a)*(k^2+3*k^3*z 0)*(z i)^2) := by
  have ht : Vanish 0 (fun _ z => axial'' k (z 0)) := by
    convert (Vanish.const ((1+a)*(2*k^2))).add (mono 0 0 1 ((1+a)*6*k^3) (by decide)) using 1
    funext _ z; unfold axial''; ring
  have ha : Vanish 0 (fun _ z => A'' k (z 0)) := by
    simpa only [sub_add_cancel] using ((lowA'' k).lower (m:=0) (by decide)).add ht
  convert (ha.mul (lowV i)).add ((lowA'' k).mul (mono i 2 2 (1/2) le_rfl)) using 1
  funext _ z; unfold axial''; ring

private theorem prod1 (k : ℝ) (i : Fin 3) :
    Vanish 3 (fun _ z => A' k (z 0)*V' (z i)-(1+a)*(k*z i+2*k^2*z 0*z i)) := by
  have ht : Vanish 0 (fun _ z => axial' k (z 0)) := by
    convert ((Vanish.const ((1+a)*k)).add (mono 0 0 1 ((1+a)*2*k^2) (by decide))).add
      (mono 0 0 2 ((1+a)*3*k^3) (by decide)) using 1
    funext _ z; unfold axial'; ring
  have ha : Vanish 0 (fun _ z => A' k (z 0)) := by
    simpa only [sub_add_cancel] using ((lowA' k).lower (m:=0) (by decide)).add ht
  have he := ((lowA' k).lower (m:=2) (by decide)).add (mono 0 2 2 ((1+a)*3*k^3) le_rfl)
  convert (ha.mul (lowV' i)).add (he.mul (coord i)) using 1
  funext _ z; unfold axial'; ring

private theorem prod2 (k : ℝ) (i : Fin 3) :
    Vanish 3 (fun _ z => 1+A k (z 0)*V'' (z i)-
      ((1+a)*(1+k*z 0+k^2*(z 0)^2)-12*a*(z i)^2)) := by
  have ht : Vanish 1 (fun _ z => axial k (z 0)-a) := by
    convert ((mono 0 1 1 ((1+a)*k) le_rfl).add (mono 0 1 2 ((1+a)*k^2) (by decide))).add
      (mono 0 1 3 ((1+a)*k^3) (by decide)) using 1
    funext _ z; unfold axial; ring
  have hm : Vanish 1 (fun _ z => A k (z 0)-a) := by
    convert ((lowA k).lower (m:=1) (by decide)).add ht using 1
    funext _ z; ring
  have ha : Vanish 0 (fun _ z => A k (z 0)) := by
    simpa only [sub_add_cancel] using (hm.lower (m:=0) (by decide)).add (Vanish.const a)
  have he := ((lowA k).lower (m:=3) (by decide)).add (mono 0 3 3 ((1+a)*k^3) le_rfl)
  convert ((ha.mul (lowV'' i)).add he).sub (hm.mul (mono i 2 2 12 le_rfl)) using 1
  funext _ z; unfold axial; ring

theorem vanish00 : Vanish 4 (fun _ z => gradientMatrix potential z 0 0 -
    (1+a)*(c^2*((z 1)^2+(z 2)^2)+3*c^3*z 0*((z 1)^2-(z 2)^2))) := by
  convert (lowR.add (prod0 c 1)).add (prod0 (-c) 2) using 1
  funext _ z
  rw [gradientMatrix,hess_potential]
  simp; ring

theorem vanish01 : Vanish 3 (fun _ z => gradientMatrix potential z 0 1 -
    (1+a)*(c*z 1+2*c^2*z 0*z 1)) := by
  convert prod1 c 1 using 1
  funext _ z; rw [gradientMatrix,hess_potential]; simp

theorem vanish02 : Vanish 3 (fun _ z => gradientMatrix potential z 0 2 -
    (1+a)*(-c*z 2+2*c^2*z 0*z 2)) := by
  convert prod1 (-c) 2 using 1
  funext _ z; rw [gradientMatrix,hess_potential]; simp [sub_eq_add_neg]

theorem vanish11 : Vanish 3 (fun _ z => gradientMatrix potential z 1 1 -
    ((1+a)*(1+c*z 0+c^2*(z 0)^2)-12*a*(z 1)^2)) := by
  convert prod2 c 1 using 1
  funext _ z; rw [gradientMatrix,hess_potential]; simp

theorem vanish22 : Vanish 3 (fun _ z => gradientMatrix potential z 2 2 -
    ((1+a)*(1-c*z 0+c^2*(z 0)^2)-12*a*(z 2)^2)) := by
  convert prod2 (-c) 2 using 1
  funext _ z; rw [gradientMatrix,hess_potential]; simp [sub_eq_add_neg]

end Milton.P4.Patch.Profile
