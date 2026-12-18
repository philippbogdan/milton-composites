import Milton.P11.Edge
import Milton.P11.Interpolation

/-! Derivatives of the macro and face Airy formulas, and stress
exclusion at every point outside the safe set in the hexagon. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology InnerProductSpace

@[fun_prop] theorem macro_smooth (ε : ℝ) : ContDiff ℝ ∞ (macroQuad ε) := by
  unfold macroQuad horiz vert
  fun_prop

def macroH (ε : ℝ) : V 2 := shear 1 (ε * Real.sqrt 3)

theorem macro_pair (ε : ℝ) : ⟪shear 1 0,macroH ε⟫_ℝ = 2 := by
  rw [macroH,shear_inner]
  ring

theorem macro_hessian (ε : ℝ) (i j : Fin 2) (z : X 2) :
    partialX i (partialX j (macroQuad ε)) z =
      if i = j then if i = 0 then -1 else 1 else -(ε * Real.sqrt 3) := by
  have hx : ContDiff ℝ ∞ horiz := by unfold horiz; fun_prop
  have hy : ContDiff ℝ ∞ vert := by unfold vert; fun_prop
  have h : macroQuad ε = fun x =>
      (-1/2) * (horiz x * horiz x) + (1/6) * (vert x * vert x) -
        ε * (horiz x * vert x) := by
    funext x
    unfold macroQuad
    ring
  rw [h,partial_sub₂ ((contDiff_const.mul (hx.mul hx)).add
    (contDiff_const.mul (hy.mul hy))) (contDiff_const.mul (hx.mul hy)),
    partial_sum₂ (contDiff_const.mul (hx.mul hx)) (contDiff_const.mul (hy.mul hy)),
    partial_scale₂ _ (hx.mul hx),partial_scale₂ _ (hy.mul hy),partial_scale₂ _ (hx.mul hy),
    partial_prod₂ hx hx, partial_prod₂ hy hy, partial_prod₂ hx hy]
  simp only [show partialX j horiz = _ from funext (horiz_partial j),
    show partialX j vert = _ from funext (vert_partial j),
    partialX_const, horiz_partial,vert_partial]
  fin_cases i <;> fin_cases j <;> norm_num

theorem macro_airy (ε : ℝ) (z : X 2) : airy (macroQuad ε) z = macroH ε := by
  apply plane_ext <;> simp [airy,macro_hessian,macroH]

theorem localQuad_eq (ε : ℝ) (e : Face) :
    localQuad ε e = fun z => macroQuad ε z +
      (ca e.1 - 3*ε*da e.1)*dir e.2 * offset e z + (ca e.1 - 3*ε*da e.1)/2 +
      (da e.1 + ε*ca e.1) * dir e.2 * along e z := by
  funext z
  have hm : macroQuad ε z = -(ca e.1 - 3*ε*da e.1) * (u e.1 z)^2 / 2 +
      (ca e.1 - 3*ε*da e.1) * (v e.1 z)^2 / 6 -
      (da e.1 + ε*ca e.1) * u e.1 z * v e.1 z := by
    generalize e.1 = i
    fin_cases i <;> norm_num [macroQuad,ca,da,u,v] <;> ring
  rw [hm]
  unfold localQuad offset along
  linear_combination ((ca e.1 - 3*ε*da e.1)/2) * dir_sq e.2

theorem partial_const₂ (a : ℝ) (i j : Fin 2) (z : X 2) :
    partialX i (partialX j (fun _ => a)) z = 0 := by
  rw [show partialX j (fun _ : X 2 => a) = fun _ => 0 from funext (partialX_const a j),
    partialX_const]

theorem local_hessian (ε : ℝ) (e : Face) (i j : Fin 2) (z : X 2) :
    partialX i (partialX j (localQuad ε e)) z =
    partialX i (partialX j (macroQuad ε)) z := by
  rw [localQuad_eq,partial_sum₂ (((macro_smooth ε).add
    (contDiff_const.mul (offset_smooth _))).add contDiff_const)
    (contDiff_const.mul (along_smooth _)),
    partial_sum₂ ((macro_smooth ε).add (contDiff_const.mul (offset_smooth _))) contDiff_const,
    partial_sum₂ (macro_smooth ε) (contDiff_const.mul (offset_smooth _)),
    partial_scale₂ _ (offset_smooth _),partial_scale₂ _ (along_smooth _)]
  simp only [show partialX j (offset e) = _ from funext (offset_partial e j),
    show partialX j (along e) = _ from funext (v_partial e.1 j), partial_const₂,
    partialX_const, mul_zero, add_zero]

theorem cross_hessian (ε : ℝ) (e : Face) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (z : X 2) :
    partialX i (partialX j (fun x => g (crossCoord ε e x))) z =
      R ε e.1 j * (deriv (deriv g) (crossCoord ε e z) * R ε e.1 i) := by
  have h : partialX j (fun x => g (crossCoord ε e x)) =
      fun x => R ε e.1 j * deriv g (crossCoord ε e x) := by
    funext x
    rw [partial_comp hg (cross_smooth ε e),cross_partial,mul_comm]
  have hs : ContDiff ℝ ∞ (fun x => deriv g (crossCoord ε e x)) :=
    (smooth_deriv hg).comp (cross_smooth ε e)
  rw [h,partial_const_mul _ hs,partial_comp (smooth_deriv hg) (cross_smooth ε e),cross_partial]

theorem edge_hessian (ε : ℝ) (e : Face) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (z : X 2) :
    partialX i (partialX j (edgeG ε g e)) z =
      ca e.1 * (R ε e.1 j * (deriv (deriv g) (crossCoord ε e z) * R ε e.1 i)) -
        partialX i (partialX j (macroQuad ε)) z := by
  have hs : ContDiff ℝ ∞ (fun x => g (crossCoord ε e x)) := hg.comp (cross_smooth ε e)
  unfold edgeG
  rw [partial_sub₂ ((contDiff_const.mul hs).sub contDiff_const) (localQuad_smooth ε e),
    partial_sub₂ (contDiff_const.mul hs) contDiff_const,partial_const₂,sub_zero,
    partial_scale₂ _ hs,cross_hessian _ _ hg,local_hessian]

theorem edge_hole (ε : ℝ) (e : Face) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {z : X 2} (hz : deriv (deriv g) (crossCoord ε e z) = 0) :
    macroH ε + airy (edgeG ε g e) z = 0 := by
  rw [← macro_airy ε z]
  simp only [airy,m2_add,edge_hessian _ _ hg,hz,zero_mul,mul_zero,zero_sub,neg_neg,
    add_neg_cancel,neg_add_cancel,m2_zero]

variable {b C : ℝ} (p : RodData b C) (f : X 2 → ℝ)

def potential (n : ℕ) := extend (insideG p f n)
def sheetStress (n : ℕ) : Field 2 := fun z => macroH (b^2) + airy (potential p f n) z

theorem potential_periodic (n : ℕ) : periodic tri (potential p f n) :=
  (insideG_fits p f n).periodic

theorem potential_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (potential p f n) := (insideG_fits p f n).smooth (insideG_smooth p hf n)

theorem sheetStress_periodic (hf : ContDiff ℝ ∞ f) (n : ℕ) : periodic tri (sheetStress p f n) :=
  fun m x => congrArg (macroH (b^2) + ·)
    (airy_periodic (potential_smooth p f hf n) (potential_periodic p f n) m x)

theorem sheetStress_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (sheetStress p f n) :=
  contDiff_const.add (airy_smooth (potential_smooth p f hf n))

theorem sheetStress_hole {z : X 2} (hz : z ∈ hex) (hn : ¬ Safe b p.S z) :
    ∀ᶠ n in atTop, sheetStress p f n z = 0 := by
  unfold Safe at hn
  push Not at hn
  obtain ⟨e,he,h⟩ := hn
  have hd : Deep 9 b e z := by
    unfold Near at he
    unfold Deep
    linarith [p.small.pos]
  have ht : ∀ᶠ n in atTop, deriv (deriv (p.g n)) (crossCoord (b^2) e z) = 0 := by
    by_cases hi : crossCoord (b^2) e z ∈ Ioo (-1+100*b) (1-100*b)
    · exact p.holes _ (h (cross_interior p.small hz (hd.near p.small) hi))
    · exact Eventually.of_forall fun j => p.outside j _ hi
  filter_upwards [ht] with n hh
  have h' : potential p f n =ᶠ[𝓝 z] edgeG (b^2) (p.g n) e :=
    ((insideG_fits p f n).germ hz).trans (blend_face p.small (edgeG_agree p n) f hz hd)
  unfold sheetStress
  rw [airy_local h']
  exact edge_hole _ _ (p.gs n) hh

end Milton.P11
