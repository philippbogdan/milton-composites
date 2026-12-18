import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Signed tractions on consecutive unit tiles. Choose a smooth G with
tails zero and x²/2. The transition G'' has a derivative with mass
one and first moment zero. An ordinary tile is the difference of two
translated transitions, with a reflected transition at the very last end.
Mass and first moment follow from the affine tails of a second primitive.
-/
noncomputable section
namespace Milton.Elastic.Frame
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Taper

variable {w : ℝ} {H G : ℝ → ℝ}

private theorem deriv_smooth (h : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (deriv H) :=
  (contDiff_infty_iff_deriv.mp h).2

private theorem deriv_at (h : ContDiff ℝ ∞ H) (t : ℝ) :
    HasDerivAt H (deriv H t) t :=
  ((contDiff_infty_iff_deriv.mp h).1 t).hasDerivAt

/-- A second primitive with the exact two outer jets. -/
structure Ramp (H : ℝ → ℝ) (a b c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  order : a < b
  left : ∀ x ≤ a, H =ᶠ[𝓝 x] fun _ => 0
  right : ∀ x ≥ b, H =ᶠ[𝓝 x] fun t => t-c

private theorem slope (c : ℝ) : deriv (fun t : ℝ => t-c) = fun _ => 1 :=
  funext fun x => ((hasDerivAt_id' x).sub_const c).deriv

theorem Ramp.moments {a b c : ℝ} (h : Ramp H a b c) :
    tsupport (deriv (deriv H)) ⊆ Icc a b ∧
    (∫ x, deriv (deriv H) x) = 1 ∧ (∫ x, x * deriv (deriv H) x) = c := by
  have hzero (x : ℝ) (hx : x ∉ Ioo a b) :
      deriv (deriv H) =ᶠ[𝓝 x] fun _ => 0 := by
    rcases le_or_gt x a with he|he
    · simpa using (h.left x he).deriv.deriv
    · have hb : b ≤ x := le_of_not_gt fun hh => hx ⟨he,hh⟩
      simpa [slope] using (h.right x hb).deriv.deriv
  have he (x : ℝ) (hx : x ∉ Ioc a b) : deriv (deriv H) x = 0 :=
    (hzero x (fun h => hx ⟨h.1,h.2.le⟩)).self_of_nhds
  have h₀ := h.left a le_rfl
  have h₁ := h.right b le_rfl
  have ha : deriv H a = 0 := by rw [h₀.deriv_eq, deriv_const]
  have hb : deriv H b = 1 := by rw [h₁.deriv_eq, slope]
  have hd := deriv_smooth h.smooth
  have hc := (deriv_smooth hd).continuous
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_contra hh
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (hzero x (fun h => hh (Ioo_subset_Icc_self h)))) hx
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,
      ← intervalIntegral.integral_of_le h.order.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_at hd t)
        (hc.intervalIntegrable _ _), ha,hb,sub_zero]
  · have he' (x : ℝ) (hx : x ∉ Ioc a b) : x * deriv (deriv H) x = 0 := by rw [he x hx,mul_zero]
    have hp (x : ℝ) : HasDerivAt (fun t => t * deriv H t - H t)
        (x * deriv (deriv H) x) x := by
      convert ((hasDerivAt_id' x).mul (deriv_at hd x)).sub (deriv_at h.smooth x) using 1
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he',
      ← intervalIntegral.integral_of_le h.order.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t)
        ((continuous_id.mul hc).intervalIntegrable _ _), ha,hb,h₀.self_of_nhds,h₁.self_of_nhds]
    ring

def halfSq (x : ℝ) := x*x/2

private theorem half_smooth : ContDiff ℝ ∞ halfSq :=
  (contDiff_id.mul contDiff_id).div_const _

private theorem half_deriv : deriv halfSq = fun t => t := by
  funext x
  have he : HasDerivAt halfSq x x := by
    convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1
    · ext t; rfl
    · ring
  exact he.deriv

private theorem id_deriv : deriv (fun t : ℝ => t) = (fun _ => 1) :=
  funext fun x => (hasDerivAt_id' x).deriv

structure Profile (w : ℝ) (G : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  left : ∀ t ≤ w, G =ᶠ[𝓝 t] fun _ => 0
  right : ∀ t ≥ 2*w, G =ᶠ[𝓝 t] halfSq

theorem exists_profile (hw : 0 < w) : ∃ G, Profile w G := by
  let G := fun t => halfSq t * Real.smoothTransition (2*t/w - 5/2)
  have h : ContDiff ℝ ∞ G :=
    half_smooth.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))
  refine ⟨G,h,?_,?_⟩
  · intro t ht
    filter_upwards [gt_mem_nhds (show t < 5*w/4 by linarith)] with x hx
    have hl : 2*x/w - 5/2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hw).mpr (by linarith))
    simp only [G,Real.smoothTransition.zero_of_nonpos hl,mul_zero]
  · intro t ht
    filter_upwards [lt_mem_nhds (show 7*w/4 < t by linarith)] with x hx
    have hl : 1 ≤ 2*x/w - 5/2 := by
      have := (le_div_iff₀ hw).mpr (show (7/2:ℝ)*w ≤ 2*x by linarith)
      linarith
    simp only [G,Real.smoothTransition.one_of_one_le hl,mul_one]

theorem Profile.ramp (h : Profile w G) (hw : 0 < w) : Ramp (deriv G) w (2*w) 0 where
  smooth := deriv_smooth h.smooth
  order := by linarith
  left x hx := by simpa using (h.left x hx).deriv
  right x hx := by simpa [half_deriv] using (h.right x hx).deriv

theorem Profile.bounds (h : Profile w G) (hw : 0 < w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t, |deriv (deriv G) t| ≤ K ∧ |deriv (deriv (deriv G)) t| ≤ K := by
  have hd := deriv_smooth (deriv_smooth h.smooth)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := w) (b := 2*w)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := w) (b := 2*w)).exists_bound_of_continuousOn
    (deriv_smooth hd).continuous.continuousOn
  let K := max 1 (max A B)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,hk,fun t => ?_⟩
  by_cases ht : t ∈ Icc w (2*w)
  · simpa only [Real.norm_eq_abs] using
      And.intro ((hA t ht).trans ((le_max_left A B).trans (le_max_right 1 _)))
        ((hB t ht).trans ((le_max_right A B).trans (le_max_right 1 _)))
  have hz := (h.ramp hw).moments.1
  have he : deriv (deriv (deriv G)) t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht' => ht (hz ht'))
  rw [he,abs_zero]
  refine ⟨?_, by linarith⟩
  rcases le_or_gt t w with hl|hl
  · rw [(h.left t hl).deriv.deriv_eq,show deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 from
      funext fun _ => deriv_const _ _,deriv_const,abs_zero]
    linarith
  · have hr : 2*w ≤ t := le_of_not_ge fun hle => ht ⟨hl.le,hle⟩
    rw [(h.right t hr).deriv.deriv_eq,half_deriv,id_deriv,abs_one]
    exact hk

/-- A translated step, with a reflected endpoint at the right of the row. -/
def step (G : ℝ → ℝ) (M k : ℕ) : ℝ → ℝ :=
  if k < M then fun x => G (x-k)
  else fun x => halfSq ((M:ℝ)-x) - G ((M:ℝ)-x)

def tile (G : ℝ → ℝ) (M k : ℕ) : ℝ → ℝ :=
  fun x => step G M k x - step G M (k+1) x

private theorem smooth_step (h : ContDiff ℝ ∞ G) (M k : ℕ) :
    ContDiff ℝ ∞ (step G M k) := by
  unfold step
  split
  · exact h.comp (contDiff_id.sub contDiff_const)
  · exact (half_smooth.sub h).comp (contDiff_const.sub contDiff_id)

private theorem deriv_shift (h : ContDiff ℝ ∞ H) (c : ℝ) :
    deriv (fun x => H (x-c)) = fun x => deriv H (x-c) := by
  funext x
  simpa [Function.comp_def] using ((deriv_at h (x-c)).comp x ((hasDerivAt_id' x).sub_const c)).deriv

private theorem deriv_reverse (h : ContDiff ℝ ∞ H) (c : ℝ) :
    deriv (fun x => H (c-x)) = fun x => -deriv H (c-x) := by
  funext x
  simpa [Function.comp_def] using ((deriv_at h (c-x)).comp x ((hasDerivAt_id' x).const_sub c)).deriv

private theorem deriv_difference (h : ContDiff ℝ ∞ H) (g : ContDiff ℝ ∞ G) :
    deriv (fun x => H x - G x) = fun x => deriv H x - deriv G x :=
  funext fun x => ((deriv_at h x).sub (deriv_at g x)).deriv

private theorem second_difference (h : ContDiff ℝ ∞ H) (g : ContDiff ℝ ∞ G) (x : ℝ) :
    deriv (deriv (fun y => H y - G y)) x =
      deriv (deriv H) x - deriv (deriv G) x := by
  rw [deriv_difference h g,deriv_difference (deriv_smooth h) (deriv_smooth g)]

private theorem second_reverse (h : ContDiff ℝ ∞ H) (c x : ℝ) :
    deriv (deriv (fun t => H (c-t))) x = deriv (deriv H) (c-x) := by
  have hneg (f : ℝ → ℝ) : deriv (fun t => -f t) = fun t => -deriv f t := by
    ext t
    exact deriv.neg
  rw [deriv_reverse h,hneg (fun y => deriv H (c-y)),deriv_reverse (deriv_smooth h)]
  exact neg_neg _

private theorem second_step (h : ContDiff ℝ ∞ G) (M k : ℕ) (x : ℝ) :
    deriv (deriv (step G M k)) x =
      if k < M then deriv (deriv G) (x-k) else 1-deriv (deriv G) (M-x) := by
  unfold step
  split
  · rw [deriv_shift h, deriv_shift (deriv_smooth h)]
  · rw [second_difference (H := fun y => halfSq ((M:ℝ)-y)) (G := fun y => G ((M:ℝ)-y))
          (half_smooth.comp (contDiff_const.sub contDiff_id))
          (h.comp (contDiff_const.sub contDiff_id)),
        second_reverse half_smooth,second_reverse h,half_deriv,id_deriv]

private theorem second_tile (h : ContDiff ℝ ∞ G) (M k : ℕ) (x : ℝ) :
    deriv (deriv (tile G M k)) x =
     deriv (deriv (step G M k)) x - deriv (deriv (step G M (k+1))) x :=
  second_difference (smooth_step h M k) (smooth_step h M (k+1)) x

private theorem telescope (f : ℕ → ℝ) (M : ℕ) :
    (∑ i : Fin M, (f i.val - f (i.val+1))) = f 0 - f M := by
  induction M generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hi := ih (fun j => f (j+1))
    change f 0 - f 1 + (∑ i : Fin n, (f (i.val+1) - f (i.val+1+1))) = _
    rw [hi]
    ring

private theorem tile_ramp (h : Profile w G) (hw : 0 < w) (hw' : w < 1/8)
    {M : ℕ} (i : Fin M) :
    Ramp (tile G M i.val) ((i.val:ℝ) + w)
      (min ((M:ℝ)-w) ((i.val:ℝ)+1+2*w)) (i.val+1/2) := by
  have hle : (i.val:ℝ)+1 ≤ M := by exact_mod_cast (show i.val+1 ≤ M from i.isLt)
  refine ⟨(smooth_step h.smooth M i.val).sub (smooth_step h.smooth M (i.val+1)),
    lt_min (by linarith) (by linarith),?_,?_⟩
  · intro x hx
    have hi := (continuous_id.sub (continuous_const (y := (i.val:ℝ)))).continuousAt.eventually
      (h.left (x-i.val) (by linarith))
    by_cases hk : i.val+1 < M
    · have hj := (continuous_id.sub (continuous_const (y := ((i.val+1:ℕ):ℝ)))).continuousAt.eventually
        (h.left (x-((i.val+1:ℕ):ℝ)) (by push_cast; linarith))
      filter_upwards [hi,hj] with y he he'
      simp only [Pi.sub_apply,id_eq] at he he'
      simp only [tile,step,ite_eq_left i.isLt,ite_eq_left hk,he,he',sub_zero]
    · have hj := ((continuous_const (y := (M:ℝ))).sub continuous_id).continuousAt.eventually
        (h.right ((M:ℝ)-x) (by linarith))
      filter_upwards [hi,hj] with y he he'
      simp only [Pi.sub_apply,id_eq] at he he'
      simp only [tile,step,ite_eq_left i.isLt,ite_eq_right hk,he,he',sub_self]
  · intro x hx
    by_cases hk : i.val+1 < M
    · have hm : (i.val:ℝ)+1+1 ≤ M := by
        exact_mod_cast (show i.val+1+1 ≤ M from hk)
      rw [min_eq_right (by linarith)] at hx
      have hi := (continuous_id.sub (continuous_const (y := (i.val:ℝ)))).continuousAt.eventually
        (h.right (x-i.val) (by linarith))
      have hj := (continuous_id.sub (continuous_const (y := ((i.val+1:ℕ):ℝ)))).continuousAt.eventually
        (h.right (x-((i.val+1:ℕ):ℝ)) (by push_cast; linarith))
      filter_upwards [hi,hj] with y he he'
      simp only [Pi.sub_apply,id_eq] at he he'
      simp only [tile,step,ite_eq_left i.isLt,ite_eq_left hk,he,he',halfSq]
      push_cast
      ring
    · have hm : (M:ℝ) = i.val + 1 := by
        exact_mod_cast (show M = i.val+1 from le_antisymm (le_of_not_gt hk) i.isLt)
      rw [min_eq_left (by linarith)] at hx
      have hi := (continuous_id.sub (continuous_const (y := (i.val:ℝ)))).continuousAt.eventually
        (h.right (x-i.val) (by linarith))
      have hj := ((continuous_const (y := (M:ℝ))).sub continuous_id).continuousAt.eventually
        (h.left ((M:ℝ)-x) (by linarith))
      filter_upwards [hi,hj] with y he he'
      simp only [Pi.sub_apply,id_eq] at he he'
      simp only [tile,step,ite_eq_left i.isLt,ite_eq_right hk,he,he',sub_zero]
      rw [hm]
      unfold halfSq
      ring

private theorem bound_step (h : Profile w G) {K : ℝ}
    (hk : ∀ t, |deriv (deriv G) t| ≤ K) (M k : ℕ) (t : ℝ) :
    |deriv (deriv (step G M k)) t| ≤ 1+K := by
  rw [second_step h.smooth]
  split
  · exact (hk _).trans (by linarith)
  · exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hk _) _)

private theorem sum_tiles (h : Profile w G) {M : ℕ} (hm : 0 < M) (s : ℝ) :
    ∑ i : Fin M, deriv (deriv (tile G M i.val)) s =
      deriv (deriv G) s + deriv (deriv G) ((M:ℝ)-s) - 1 := by
  simp_rw [second_tile h.smooth]
  rw [telescope (fun k => deriv (deriv (step G M k)) s) M,
    second_step h.smooth, second_step h.smooth]
  simp only [ite_eq_left hm,Nat.cast_zero,sub_zero,lt_self_iff_false,ite_false]
  ring

end Taper
open Taper

/-- Tapered traction profile and the finite tile decomposition. No
positivity condition is imposed on the signed boundary forces. -/
theorem tile_taper {w : ℝ} (hw : 0 < w) (hw' : w < 1/8) :
    ∃ (C : ℝ) (φ : ℝ → ℝ), 0 < C ∧ ContDiff ℝ ∞ φ ∧
      (∀ s ≤ w, φ s = 0) ∧ (∀ s ≥ 2*w, φ s = 1) ∧
      (∀ s, |φ s| ≤ C) ∧ (∀ s, |deriv φ s| ≤ C) ∧
      tsupport (deriv φ) ⊆ Icc w (2*w) ∧
      (∫ s, deriv φ s) = 1 ∧ (∫ s, s * deriv φ s) = 0 ∧
      ∀ M : ℕ, 0 < M → ∃ q : Fin M → ℝ → ℝ,
        (∀ s, ∑ k, q k s = φ s + φ ((M:ℝ)-s) - 1) ∧
        ∀ k, ContDiff ℝ ∞ (q k) ∧
          tsupport (q k) ⊆ Icc w ((M:ℝ)-w) ∩ Icc (k.val:ℝ) ((k.val:ℝ)+1+2*w) ∧
          (∀ s, |q k s| ≤ C) ∧ (∫ s, q k s) = 1 ∧
          (∫ s, s * q k s) = (k.val:ℝ) + 1/2 := by
  obtain ⟨G,h⟩ := exists_profile hw
  obtain ⟨hS,hI,hM⟩ := (h.ramp hw).moments
  obtain ⟨K,hk,hb⟩ := h.bounds hw
  refine ⟨2*(1+K),deriv (deriv G),by linarith,deriv_smooth (deriv_smooth h.smooth),
    ?_,?_,fun s => (hb s).1.trans (by linarith),fun s => (hb s).2.trans (by linarith),
    hS,hI,hM,?_⟩
  · intro s hs
    rw [((h.ramp hw).left s hs).deriv_eq, deriv_const]
  · intro s hs
    rw [((h.ramp hw).right s hs).deriv_eq, slope]
  · intro M hm
    refine ⟨fun k => deriv (deriv (tile G M k.val)),sum_tiles h hm,?_⟩
    intro i
    have hi := tile_ramp h hw hw' i
    obtain ⟨hsi,hei,hmi⟩ := hi.moments
    refine ⟨deriv_smooth (deriv_smooth hi.smooth),?_,?_,hei,hmi⟩
    · intro x hx
      obtain ⟨hl,hr⟩ := hsi hx
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
      have hn : 0 ≤ (i.val:ℝ) := by positivity
      exact ⟨⟨by linarith,h₁⟩,⟨by linarith,h₂⟩⟩
    · intro s
      change |deriv (deriv (tile G M i.val)) s| ≤ _
      rw [second_tile h.smooth]
      have ht := bound_step h (fun t => (hb t).1) M
      exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (ht _ _) (ht _ _))

end Milton.Elastic.Frame
