import Milton.P9.PlanarBars
import Milton.P11.Airy
import Milton.P11.Interpolation

/-! Planar Airy algebra for a single straight profile and for a
quadratic of prescribed stress. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P11 MeasureTheory Set Filter Topology
open scoped ContDiff

variable {f g : Pt → ℝ}

theorem partial_coord (i j : I) (x : Pt) :
    partialX j (fun z : Pt => z i) x = if j=i then 1 else 0 := by
  have h : fderiv ℝ (fun z : Pt => z i) x = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.fderiv
  unfold partialX
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

@[fun_prop] theorem transverse_smooth (i : I) (d : ℝ) : ContDiff ℝ ∞ (transverse i d) := by
  unfold transverse
  fun_prop

theorem transverse_partial (i : I) (d : ℝ) (j : I) (x : Pt) :
    partialX j (transverse i d) x = if j=i then -d else 1 := by
  have hs (k : I) : ContDiff ℝ ∞ (fun z : Pt => z k) := by fun_prop
  unfold transverse
  rw [partialX_sub (hs _) (contDiff_const.mul (hs _)), partial_const_mul _ (hs _),
    partial_coord,partial_coord]
  fin_cases i <;> fin_cases j <;> simp

theorem airy_const (a : ℝ) (x : Pt) : airy (fun _ => a) x = 0 := by
  have he (j : I) : partialX j (fun _ : Pt => a) = fun _ => 0 :=
    funext (partialX_const _ _)
  simp only [airy,he,partialX_const,neg_zero,m2_zero]

theorem airy_coord (i : I) (x : Pt) : airy (fun z : Pt => z i) x = 0 := by
  have he (j : I) : partialX j (fun z : Pt => z i) = fun _ => if j=i then 1 else 0 :=
    funext (partial_coord i j)
  simp only [airy,he,partialX_const,neg_zero,m2_zero]

theorem airy_scale (a : ℝ) (hf : ContDiff ℝ ∞ f) (x : Pt) :
    airy (fun z => a*f z) x = a • airy f x := by
  apply plane_ext <;> simp [airy,partial_scale₂ _ hf]

theorem airy_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Pt) :
    airy (fun z => f z - g z) x = airy f x - airy g x := by
  apply plane_ext <;> simp [airy,partial_sub₂ hf hg]
  ring

theorem airy_affine (a b c : ℝ) (i : I) (x : Pt) :
    airy (fun z : Pt => a*z i+b*z (perp i)+c) x = 0 := by
  have hs (k : I) : ContDiff ℝ ∞ (fun z : Pt => z k) := by fun_prop
  rw [airy_add ((contDiff_const.mul (hs _)).add (contDiff_const.mul (hs _))) contDiff_const,
    airy_add (contDiff_const.mul (hs _)) (contDiff_const.mul (hs _)),
    airy_scale _ (hs _),airy_scale _ (hs _),airy_coord,airy_coord,airy_const]
  simp

theorem ridge_hessian (i : I) (d : ℝ) {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F)
    (j k : I) (x : Pt) :
    partialX j (partialX k (fun z => F (transverse i d z))) x =
    (if k=i then -d else 1) * (deriv (deriv F) (transverse i d x) * (if j=i then -d else 1)) := by
  have he : partialX k (fun z => F (transverse i d z)) =
      fun z => (if k=i then -d else 1)*deriv F (transverse i d z) := by
    funext z
    rw [partial_comp hf (transverse_smooth _ _),transverse_partial,mul_comm]
  have ht : ContDiff ℝ ∞ (fun z => deriv F (transverse i d z)) :=
    (smooth_deriv hf).comp (transverse_smooth i d)
  rw [he,partial_const_mul _ ht,
    partial_comp (smooth_deriv hf) (transverse_smooth i d),transverse_partial]

theorem airy_ridge (i : I) (d : ℝ) {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (x : Pt) :
    airy (fun z => F (transverse i d z)) x =
      deriv (deriv F) (transverse i d x) • axisStress i d := by
  fin_cases i <;> apply plane_ext <;> simp [airy,ridge_hessian _ _ hf,axisStress_eq,ray,xy] <;> ring

def quad (H : V 2) (x : Pt) :=
  H.val (0,0)/2 * (x 1*x 1) + H.val (1,1)/2 * (x 0*x 0) - H.val (0,1) * (x 0*x 1)

@[fun_prop] theorem quad_smooth (H : V 2) : ContDiff ℝ ∞ (quad H) := by
  unfold quad
  fun_prop

theorem quad_eq (H : V 2) (i : I) (x : Pt) :
    quad H x = H.val (i,i)/2 * (x (perp i))^2 + H.val (perp i,perp i)/2 * (x i)^2 -
      H.val (0,1) * x i * x (perp i) := by
  fin_cases i <;> simp [quad] <;> ring

theorem partial_product (i j k l : I) (x : Pt) :
    partialX i (partialX j (fun z : Pt => z k * z l)) x =
      (if j=l then 1 else 0) * (if i=k then 1 else 0) +
      (if j=k then 1 else 0) * (if i=l then 1 else 0) := by
  have hs (a : I) : ContDiff ℝ ∞ (fun z : Pt => z a) := by fun_prop
  have he (a : I) : partialX j (fun z : Pt => z a) = fun _ => if j=a then 1 else 0 :=
    funext (partial_coord a j)
  rw [partial_prod₂ (hs k) (hs l)]
  simp only [he,partialX_const,partial_coord,mul_zero,zero_add]

theorem airy_quad (H : V 2) (x : Pt) : airy (quad H) x = H := by
  have hs (a : I) : ContDiff ℝ ∞ (fun z : Pt => z a) := by fun_prop
  have hp (a b : I) := (hs a).mul (hs b)
  unfold quad
  apply plane_ext <;>
    simp only [airy,m2_00,m2_01,m2_11,
      partial_sub₂ ((contDiff_const.mul (hp 1 1)).add (contDiff_const.mul (hp 0 0)))
        (contDiff_const.mul (hp 0 1)),
      partial_sum₂ (contDiff_const.mul (hp 1 1)) (contDiff_const.mul (hp 0 0)),
      partial_scale₂ _ (hp 1 1),partial_scale₂ _ (hp 0 0),partial_scale₂ _ (hp 0 1),
      partial_product] <;> norm_num

theorem airy_recover (H : V 2) (hf : ContDiff ℝ ∞ f) {x : Pt}
    (h : (fun y => quad H y + f y) =ᶠ[𝓝 x] g) :
    H + airy f x = airy g x := by
  rw [← airy_local h, airy_add (quad_smooth H) hf,airy_quad]

end Milton.P9.Planar
