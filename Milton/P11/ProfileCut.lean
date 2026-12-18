import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Smooth affine continuation of the hexagonal Airy trace at both vertices.
The change near the right endpoint is b² times a fixed smooth function of
(b,(t-1)/b). In those variables the derivatives are bounded on one compact
rectangle. The reflected change treats the other endpoint.
-/

noncomputable section
namespace Milton.P11
open Set Filter Topology
open scoped ContDiff

def quartic (t : ℝ) := (t^4 + 6*t^2 - 3)/24

namespace ProfileCut

private def adjust (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((p.2 + 198) / 96) *
      (-(p.2^2) * (12 + 4*p.1*p.2 + p.1^2*p.2^2) / 24)

private theorem adjust_smooth : ContDiff ℝ ∞ adjust := by
  unfold adjust
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · fun_prop

/-- The partial derivative with b fixed. -/
private def D (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := deriv (fun y => F (p.1,y)) p.2

private theorem smooth_D {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (D F) := by
  let f := fun p : ℝ × ℝ => fun y : ℝ => F (p.1,y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    exact h.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)))
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (f p) p.2 1) :=
    hf.fderiv_apply (g := Prod.snd) (k := fun _ => 1) contDiff_snd contDiff_const (by simp)
  unfold D
  simpa only [fderiv_apply_one_eq_deriv, f] using hc

private theorem deriv_scaled {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (b a x : ℝ) :
    HasDerivAt (fun t => F (b, (a*t-1)/b)) (D F (b,(a*x-1)/b) * (a/b)) x := by
  have hx : HasDerivAt (fun t => (a*t-1)/b) (a/b) x := by
    simpa using (((hasDerivAt_id' x).const_mul a).sub_const (1:ℝ)).div_const b
  have hf : ContDiff ℝ ∞ (fun y : ℝ => F (b,y)) := h.comp (by fun_prop)
  exact ((hf.differentiable (by simp) ((a*x-1)/b)).hasDerivAt.comp x hx)

private theorem adjust_zero (b y : ℝ) (hy : y ≤ -198) : adjust (b,y) = 0 := by
  have h : (y + 198) / 96 ≤ 0 := by linarith
  simp [adjust, Real.smoothTransition.zero_of_nonpos h]

private theorem adjust_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b y : ℝ, b ∈ Icc (0:ℝ) 1 → y ≤ 40 →
    |adjust (b,y)| ≤ A ∧ |D adjust (b,y)| ≤ A ∧ |D (D adjust) (b,y)| ≤ A := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (-200:ℝ) 40
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd := smooth_D adjust_smooth
  have he := smooth_D hd
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
    (adjust_smooth.continuous.abs.add (hd.continuous.abs.add he.continuous.abs)).continuousOn
  refine ⟨|A|, abs_nonneg _, ?_⟩
  intro b y hb hy
  by_cases hl : -200 ≤ y
  · have hh := hA (b,y) ⟨hb,hl,hy⟩
    rw [Real.norm_eq_abs] at hh
    have hh' := (le_abs_self _).trans (hh.trans (le_abs_self _))
    simp only [Pi.add_apply] at hh'
    have h0 := abs_nonneg (adjust (b,y))
    have h1 := abs_nonneg (D adjust (b,y))
    have h2 := abs_nonneg (D (D adjust) (b,y))
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hz : (fun u => adjust (b,u)) =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds (show y < -198 by linarith)] with u hu
      exact adjust_zero _ _ hu.le
    change |adjust (b,y)| ≤ |A| ∧
      |deriv (fun u => adjust (b,u)) y| ≤ |A| ∧
      |deriv (deriv (fun u => adjust (b,u))) y| ≤ |A|
    rw [adjust_zero b y (by linarith), hz.deriv_eq, hz.deriv.deriv_eq]
    simp

private def shifted (b a t : ℝ) := (b,(a*t-1)/b)

private def cut (b t : ℝ) :=
  quartic t + b^2 * (adjust (shifted b 1 t) + adjust (shifted b (-1) t))

private def slope (b t : ℝ) :=
  (t^3+3*t)/6 + b * (D adjust (shifted b 1 t) - D adjust (shifted b (-1) t))

private def curvature (b t : ℝ) :=
  (t^2+1)/2 + D (D adjust) (shifted b 1 t) + D (D adjust) (shifted b (-1) t)

private theorem cut_smooth (b : ℝ) : ContDiff ℝ ∞ (cut b) := by
  have h (a : ℝ) : ContDiff ℝ ∞ (fun t => adjust (shifted b a t)) :=
    adjust_smooth.comp (by unfold shifted; fun_prop)
  unfold cut quartic
  exact ContDiff.add (by fun_prop) (contDiff_const.mul ((h 1).add (h (-1))))

private theorem cut_deriv (b : ℝ) : deriv (cut b) = slope b := by
  funext t
  have hk : HasDerivAt quartic ((t^3+3*t)/6) t := by
    let h := hasDerivAt_id' t
    convert ((((h.pow 4).add ((h.pow 2).const_mul 6)).sub_const 3).div_const 24) using 1
    · rfl
    norm_num
    ring
  have h := hk.add (((deriv_scaled adjust_smooth b 1 t).add
    (deriv_scaled adjust_smooth b (-1) t)).const_mul (b^2))
  refine h.deriv.trans ?_
  unfold slope shifted
  by_cases hb : b = 0
  · simp [hb]
  · field_simp
    ring

private theorem slope_deriv (b : ℝ) (hb : 0 < b) : deriv (slope b) = curvature b := by
  funext t
  have hk : HasDerivAt (fun x : ℝ => (x^3+3*x)/6) ((t^2+1)/2) t := by
    let h := hasDerivAt_id' t
    convert (((h.pow 3).add (h.const_mul 3)).div_const 6) using 1
    norm_num
    ring
  have hd := smooth_D adjust_smooth
  have h := hk.add (((deriv_scaled hd b 1 t).sub
    (deriv_scaled hd b (-1) t)).const_mul b)
  refine h.deriv.trans ?_
  unfold curvature shifted
  field_simp
  ring

private theorem cut_right {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/1000)
    (t : ℝ) (ht : 1-101*b ≤ t) :
    cut b t = 1/6 + (2/3)*(t-1) := by
  have hl : (-1*t-1)/b ≤ -198 := (div_le_iff₀ hb).mpr (by linarith)
  have hr : 1 ≤ ((1*t-1)/b + 198)/96 := by
    have hh : -102 ≤ (1*t-1)/b := (le_div_iff₀ hb).mpr (by linarith)
    linarith
  unfold cut shifted
  rw [adjust_zero _ _ hl]
  simp only [quartic, adjust, Real.smoothTransition.one_of_one_le hr]
  field_simp
  ring

private theorem cut_left {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/1000)
    (t : ℝ) (ht : t ≤ -1+101*b) :
    cut b t = 1/6 - (2/3)*(t+1) := by
  have h : cut b t = cut b (-t) := by
    simp only [cut, shifted, quartic, one_mul, neg_mul, neg_neg, even_two.neg_pow,
      show (-t)^4 = t^4 by ring]
    ring
  rw [h, cut_right hb hb' (-t) (by linarith)]
  ring

private theorem affine_flat {F : ℝ → ℝ} {t a d s : ℝ}
    (h : F =ᶠ[𝓝 t] fun x => a + d*(x-s)) : deriv (deriv F) t = 0 := by
  have hg : deriv (fun x => a + d*(x-s)) = fun _ => d := by
    funext x
    simp
  rw [h.deriv.deriv_eq,hg]
  simp

private theorem outside {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/1000)
    (t : ℝ) (ht : t ∉ Ioo (-1+100*b) (1-100*b)) :
    deriv (deriv (cut b)) t = 0 := by
  by_cases h : t ≤ -1 + 100*b
  · apply affine_flat (a := 1/6) (d := -(2/3)) (s := -1)
    filter_upwards [gt_mem_nhds (show t < -1+101*b by linarith)] with x hx
    rw [cut_left hb hb' _ hx.le]
    ring
  · have he : 1-100*b ≤ t := not_lt.mp (fun hh => ht ⟨not_le.mp h,hh⟩)
    apply affine_flat (a := 1/6) (d := 2/3) (s := 1)
    filter_upwards [lt_mem_nhds (show 1-101*b < t by linarith)] with x hx
    exact cut_right hb hb' _ hx.le

private theorem cut_core {b : ℝ} (hb : 0 < b)
    (t : ℝ) (ht : |t| ≤ 1-200*b) : cut b t = quartic t := by
  have hl : (-1*t-1)/b ≤ -198 := (div_le_iff₀ hb).mpr (by linarith [(abs_le.mp ht).1])
  have hr : (1*t-1)/b ≤ -198 := (div_le_iff₀ hb).mpr (by linarith [(abs_le.mp ht).2])
  simp only [cut, shifted, adjust_zero b _ hl, adjust_zero b _ hr, add_zero, mul_zero]

end ProfileCut

open ProfileCut

/-- The quartic can be changed only in the two end regions, while agreeing
with the full affine endpoint jets on the required rays. The enlarged
comparison interval permits oblique contacts. -/
theorem profile_cut_with_core :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1/1000 →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        (∀ t, |t| ≤ 1-200*b → f t = quartic t) ∧
        (∀ t, 1-100*b ≤ t → f t = 1/6 + (2/3)*(t-1)) ∧
        (∀ t, t ≤ -1+100*b → f t = 1/6 - (2/3)*(t+1)) ∧
        (∀ t, |t| ≤ 1+40*b → |f t - quartic t| ≤ C*b^2) ∧
        (∀ t, |t| ≤ 1+40*b → |deriv f t - (t^3+3*t)/6| ≤ C*b) ∧
        (∀ t, |deriv (deriv f) t| ≤ C) ∧
        (∀ t, t ∉ Set.Ioo (-1+100*b) (1-100*b) → deriv (deriv f) t = 0) := by
  obtain ⟨A,hA,h⟩ := adjust_bound
  refine ⟨2*A+3,by linarith,?_⟩
  intro b hb hb'
  have bounds (t : ℝ) (ht : |t| ≤ 1+40*b) (a : ℝ) (ha : a=1 ∨ a= -1) :
      |adjust (shifted b a t)| ≤ A ∧ |D adjust (shifted b a t)| ≤ A ∧
      |D (D adjust) (shifted b a t)| ≤ A := by
    apply h b _ ⟨hb.le, by linarith⟩
    apply (div_le_iff₀ hb).mpr
    rcases ha with rfl | rfl <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  refine ⟨cut b,cut_smooth b,cut_core hb,?_,?_,?_,?_,?_,outside hb hb'⟩
  · intro t ht
    exact cut_right hb hb' t (by linarith)
  · intro t ht
    exact cut_left hb hb' t (by linarith)
  · intro t ht
    have h₁ := (bounds t ht 1 (Or.inl rfl)).1
    have h₂ := (bounds t ht (-1) (Or.inr rfl)).1
    rw [cut,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg b),mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (sq_nonneg b)
  · intro t ht
    have h₁ := (bounds t ht 1 (Or.inl rfl)).2.1
    have h₂ := (bounds t ht (-1) (Or.inr rfl)).2.1
    rw [cut_deriv b]
    unfold ProfileCut.slope
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hb,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hb.le
  · intro t
    by_cases hi : t ∈ Ioo (-1+100*b) (1-100*b)
    · have hab : |t| ≤ 1+40*b := abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
      have h₁ := (bounds t hab 1 (Or.inl rfl)).2.2
      have h₂ := (bounds t hab (-1) (Or.inr rfl)).2.2
      have hs : t^2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 + t by linarith [hi.1])
          (show 0 ≤ 1 - t by linarith [hi.2])]
      rw [cut_deriv b,slope_deriv b hb,curvature]
      rcases abs_le.mp h₁ with ⟨hl,hr⟩
      rcases abs_le.mp h₂ with ⟨hl',hr'⟩
      exact abs_le.mpr ⟨by linarith [sq_nonneg t],by linarith⟩
    · rw [outside hb hb' t hi,abs_zero]
      linarith

theorem profile_cut :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1/1000 →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        (∀ t, 1-100*b ≤ t → f t = 1/6 + (2/3)*(t-1)) ∧
        (∀ t, t ≤ -1+100*b → f t = 1/6 - (2/3)*(t+1)) ∧
        (∀ t, |t| ≤ 1+40*b → |f t - quartic t| ≤ C*b^2) ∧
        (∀ t, |t| ≤ 1+40*b → |deriv f t - (t^3+3*t)/6| ≤ C*b) ∧
        (∀ t, |deriv (deriv f) t| ≤ C) ∧
        (∀ t, t ∉ Set.Ioo (-1+100*b) (1-100*b) → deriv (deriv f) t = 0) := by
  obtain ⟨C,hC,h⟩ := profile_cut_with_core
  refine ⟨C,hC,?_⟩
  intro b hb hb'
  obtain ⟨f,hf,_,hf'⟩ := h b hb hb'
  exact ⟨f,hf,hf'⟩

end Milton.P11

