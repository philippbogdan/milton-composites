import Milton.P11.Weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A common signed profile for planar bars

A smoothed positive part provides unit mass and vanishing first
moment. Two shifted copies prescribe an arbitrary affine tail.
Subtracting the quadratic from a suitable such pair gives a smooth
periodic correction, with no growing sum over the tiles of a face.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.P11 MeasureTheory Set Filter Topology
open scoped ContDiff

def ramp (t : ℝ) := t * Real.smoothTransition (t+1/2)
def density := deriv (deriv ramp)

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem density_smooth : ContDiff ℝ ∞ density :=
  smooth_deriv (smooth_deriv ramp_smooth)

theorem ramp_zero {t : ℝ} (h : t ≤ -1/2) : ramp t = 0 := by
  rw [ramp,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem ramp_full {t : ℝ} (h : 1/2 ≤ t) : ramp t = t := by
  rw [ramp,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem ramp_zero_near {t : ℝ} (h : t < -1/2) : ramp =ᶠ[𝓝 t] fun _ => 0 :=
  (gt_mem_nhds h).mono fun _ ht => ramp_zero ht.le

theorem ramp_full_near {t : ℝ} (h : 1/2 < t) : ramp =ᶠ[𝓝 t] fun x => x :=
  (lt_mem_nhds h).mono fun _ ht => ramp_full ht.le

theorem density_zero {t : ℝ} (h : 1/2 < |t|) : density t = 0 := by
  rcases lt_abs.mp h with hp|hn
  · rw [density,(ramp_full_near hp).deriv.deriv_eq]
    simp
  · rw [density,(ramp_zero_near (by linarith : t < -1/2)).deriv.deriv_eq]
    simp

theorem density_support : tsupport density ⊆ Ioo (-1) 1 := by
  have h : Function.support density ⊆ Icc (-1/2) (1/2) := by
    intro t ht
    have ha : |t| ≤ 1/2 := le_of_not_gt (fun h => ht (density_zero h))
    simpa only [mem_Icc,neg_div] using abs_le.mp ha
  exact (closure_minimal h isClosed_Icc).trans (Icc_subset_Ioo (by norm_num) (by norm_num))

private theorem density_integral {F g : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hg : deriv F = g) (hh : ∀ t, t ∉ Ioc (-1) 1 → g t = 0) :
    (∫ t, g t) = F 1 - F (-1) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1) 1) hh,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),← hg]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hs.differentiable (by simp)) t)
    ((smooth_deriv hs).continuous.intervalIntegrable _ _)

private theorem density_out (t : ℝ) (ht : t ∉ Ioc (-1) 1) : density t = 0 := by
  apply density_zero
  by_contra! h
  rw [abs_le] at h
  exact ht ⟨by linarith,by linarith⟩

theorem density_mass : (∫ t, density t) = 1 := by
  rw [density,density_integral (smooth_deriv ramp_smooth) rfl density_out,
    (ramp_full_near (by norm_num : 1/2 < (1:ℝ))).deriv_eq,
    (ramp_zero_near (by norm_num : (-1:ℝ) < -1/2)).deriv_eq]
  simp

theorem density_first : (∫ t, t * density t) = 0 := by
  let F := fun t => t*deriv ramp t-ramp t
  have hs : ContDiff ℝ ∞ F := (contDiff_id.mul (smooth_deriv ramp_smooth)).sub ramp_smooth
  have hg : deriv F = fun t => t*density t := by
    funext t
    have hd := (smooth_deriv ramp_smooth).differentiable (by simp) t
    have h := ((hasDerivAt_id' t).mul hd.hasDerivAt).sub
      ((ramp_smooth.differentiable (by simp) t).hasDerivAt)
    change deriv ((fun x : ℝ => x) * deriv ramp - ramp) t = _
    rw [h.deriv]
    unfold density
    ring
  rw [density_integral hs hg (fun t ht => by rw [density_out t ht,mul_zero])]
  simp only [F,ramp_full (by norm_num : 1/2 ≤ (1:ℝ)),ramp_zero (by norm_num : (-1:ℝ) ≤ -1/2),
    (ramp_full_near (by norm_num : 1/2 < (1:ℝ))).deriv_eq,
    (ramp_zero_near (by norm_num : (-1:ℝ) < -1/2)).deriv_eq]
  simp

def beam (ρ c t : ℝ) := ρ * ramp ((t-c)/ρ)

theorem beam_smooth (ρ c : ℝ) : ContDiff ℝ ∞ (beam ρ c) :=
  contDiff_const.mul (ramp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

variable {ρ c d t : ℝ}

theorem beam_zero (hr : 0 < ρ) (ht : t ≤ c-ρ/2) : beam ρ c t = 0 := by
  rw [beam,ramp_zero ((div_le_iff₀ hr).mpr (by linarith)),mul_zero]

theorem beam_full (hr : 0 < ρ) (ht : c+ρ/2 ≤ t) : beam ρ c t = t-c := by
  rw [beam,ramp_full ((le_div_iff₀ hr).mpr (by linarith)),mul_div_cancel₀ _ hr.ne']

theorem beam_second (hr : 0 < ρ) (c t : ℝ) :
    deriv (deriv (beam ρ c)) t = density ((t-c)/ρ) / ρ := by
  have h (t) : HasDerivAt (fun y : ℝ => (y-c)/ρ) (1/ρ) t :=
    ((hasDerivAt_id' t).sub_const c).div_const _
  have hd : deriv (beam ρ c) = fun t => deriv ramp ((t-c)/ρ) := by
    funext y
    have h₁ := ((ramp_smooth.differentiable (by simp) _).hasDerivAt.comp y
      (h y)).const_mul ρ
    rw [show deriv (beam ρ c) y = _ from h₁.deriv]
    field_simp
  rw [hd]
  have h₂ := (((smooth_deriv ramp_smooth).differentiable
    (by simp) _).hasDerivAt.comp t (h t)).deriv
  change deriv (deriv ramp ∘ fun y => (y-c)/ρ) t = _
  rw [h₂]
  unfold density
  ring

def combine (ρ c d A B t : ℝ) :=
  ((B+A*d)/(d-c))*beam ρ c t - ((B+A*c)/(d-c))*beam ρ d t

theorem combine_smooth (ρ c d A B : ℝ) : ContDiff ℝ ∞ (combine ρ c d A B) :=
  (contDiff_const.mul (beam_smooth _ _)).sub (contDiff_const.mul (beam_smooth _ _))

theorem combine_zero (hr : 0 < ρ) (hc : c < d) (ht : t ≤ c-ρ/2) (A B : ℝ) :
    combine ρ c d A B t = 0 := by
  rw [combine,beam_zero hr ht,beam_zero hr (by linarith : t ≤ d-ρ/2)]
  ring

theorem combine_full (hr : 0 < ρ) (hc : c < d) (ht : d+ρ/2 ≤ t) (A B : ℝ) :
    combine ρ c d A B t = A*t+B := by
  rw [combine,beam_full hr (by linarith : c+ρ/2 ≤ t),beam_full hr ht]
  have h := sub_pos.mpr hc
  field_simp
  ring

theorem combine_second (hr : 0 < ρ) (c d A B t : ℝ) :
    deriv (deriv (combine ρ c d A B)) t =
      ((B+A*d)/(d-c)) * (density ((t-c)/ρ)/ρ) -
        ((B+A*c)/(d-c)) * (density ((t-d)/ρ)/ρ) := by
  have h (a t) := (beam_smooth ρ a).differentiable (by simp) t
  have h' (a t) := (smooth_deriv (beam_smooth ρ a)).differentiable (by simp) t
  have hf : deriv (combine ρ c d A B) = fun t =>
      ((B+A*d)/(d-c))*deriv (beam ρ c) t - ((B+A*c)/(d-c))*deriv (beam ρ d) t := by
    funext y
    exact (((h c y).hasDerivAt.const_mul _).sub ((h d y).hasDerivAt.const_mul _)).deriv
  rw [hf,← beam_second hr,← beam_second hr]
  exact (((h' c t).hasDerivAt.const_mul _).sub ((h' d t).hasDerivAt.const_mul _)).deriv

structure Lane (D : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ D
  low : ∀ t, t ≤ 1/6 → D t = 0
  high : ∀ t, 5/6 ≤ t → D t = t-1/2

def correction (D : ℝ → ℝ) (t : ℝ) := D (Int.fract t) - Int.fract t ^ 2 / 2
def stairs (D : ℝ → ℝ) (t : ℝ) := t^2/2 + correction D t

namespace Lane
variable {D : ℝ → ℝ} (h : Lane D)

theorem correction_sub (D : ℝ → ℝ) (t : ℝ) (k : ℤ) :
    correction D (t-k) = correction D t := by
  rw [sub_eq_add_neg,← Int.cast_neg]
  simp only [correction,Int.fract_add_intCast]

include h in
theorem correction_base (h₁ : -(1:ℝ)/6 ≤ t) (h₂ : t ≤ 7/6) :
    correction D t = D t - t^2/2 := by
  rcases lt_or_ge t 0 with hl|hl
  · have he : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    rw [correction,Int.fract,he,Int.cast_neg,Int.cast_one,h.low t (by linarith),
      h.high (t- -1) (by linarith)]
    ring
  rcases lt_or_ge t 1 with hh|hh
  · have he : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hl hh)
    rw [correction,Int.fract,he,Int.cast_zero,sub_zero]
  · have he : ⌊t⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    rw [correction,Int.fract,he,Int.cast_one,h.high t (by linarith),h.low (t-1) (by linarith)]
    ring

include h in
theorem correction_germ (t : ℝ) (k : ℤ) (h₁ : -1/6 < t-k) (h₂ : t-k < 7/6) :
    correction D =ᶠ[𝓝 t] fun r => D (r-k) - (r-k)^2/2 := by
  have hc : Continuous (fun r : ℝ => r-k) := continuous_id.sub continuous_const
  filter_upwards [(hc.tendsto t).eventually (Ioo_mem_nhds h₁ h₂)] with y hy
  rw [← correction_sub D y k]
  exact h.correction_base hy.1.le hy.2.le

include h in
theorem correction_smooth : ContDiff ℝ ∞ (correction D) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let k := ⌊t⌋
  have he := h.correction_germ t k (by unfold k; linarith [Int.floor_le t])
    (by unfold k; linarith [Int.lt_floor_add_one t])
  have hs : ContDiff ℝ ∞ (fun r : ℝ => r-k) := contDiff_id.sub contDiff_const
  exact ((h.smooth.comp hs).sub ((hs.pow 2).div_const 2)).contDiffAt.congr_of_eventuallyEq he

include h in
theorem stairs_smooth : ContDiff ℝ ∞ (stairs D) :=
  ((contDiff_id.pow 2).div_const 2).add h.correction_smooth

include h in
theorem stairs_formula (k : ℤ) (h₁ : -1/6 ≤ t-k) (h₂ : t-k ≤ 7/6) :
    stairs D t = k*t-(k:ℝ)^2/2 + D (t-k) := by
  rw [stairs,← correction_sub D t k,h.correction_base h₁ h₂]
  ring

private theorem derivative_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t : ℝ, ∀ k : ℤ, f (t-k) = f t) (t : ℝ) (k : ℤ) :
    deriv f (t-k) = deriv f t := by
  have hh := ((hf.differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const (k:ℝ))).deriv
  have he : f ∘ (fun r : ℝ => r - k) = f := funext fun y => hp y k
  rw [he,mul_one] at hh
  exact hh.symm

private theorem periodic_bound {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ t : ℝ, ∀ k : ℤ, f (t-k) = f t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max 0 K,le_max_left _ _,fun t => ?_⟩
  rw [← hp t ⌊t⌋,← Real.norm_eq_abs]
  exact (hK _ ⟨sub_nonneg.mpr (Int.floor_le t),by linarith [Int.lt_floor_add_one t]⟩).trans
    (le_max_right _ _)

include h in
theorem correction_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |correction D t| ≤ C ∧ |deriv (correction D) t| ≤ C ∧
      |deriv (deriv (correction D)) t| ≤ C := by
  have hs := h.correction_smooth
  have h' := smooth_deriv hs
  have hp := correction_sub D
  have hp' := derivative_shift hs hp
  obtain ⟨A,ha,ha'⟩ := periodic_bound hs.continuous hp
  obtain ⟨B,hb,hb'⟩ := periodic_bound h'.continuous hp'
  obtain ⟨C,hc,hc'⟩ := periodic_bound (smooth_deriv h').continuous (derivative_shift h' hp')
  refine ⟨A+B+C,by positivity,fun t => ?_⟩
  exact ⟨by linarith [ha' t],by linarith [hb' t],by linarith [hc' t]⟩

end Lane

end Milton.P9.Planar
