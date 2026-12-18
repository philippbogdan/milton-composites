import Milton.Common.Certificates.TileTaper
import Milton.Common.Certificates.AxialMoment

/-!
# Two signed tapers meeting in a narrow collar

The derivatives on the outer faces have unit mass and zero first
moment about the center. The two stresses use the same transition
near the center, so the unbalanced load vanishes there when their
directions and amplitudes agree.
-/

noncomputable section
namespace Milton.P9.PressureSweep
open MeasureTheory Set Filter Topology
open scoped ContDiff

structure Taper (w : ℝ) where
  pos : 0 < w
  φ : ℝ → ℝ
  θ : ℝ → ℝ
  φs : ContDiff ℝ ∞ φ
  θs : ContDiff ℝ ∞ θ
  φl : ∀ t ≤ 3*w, φ t = 0
  φr : ∀ t ≥ 6*w, φ t = 1
  φsupp : tsupport (deriv φ) ⊆ Icc (3*w) (6*w)
  φmass : (∫ t, deriv φ t) = 1
  φmom : (∫ t, t * deriv φ t) = 0
  θl : ∀ t ≤ -w/8, θ t = 0
  θr : ∀ t ≥ w/8, θ t = 1

namespace Taper
variable {w r t : ℝ}

theorem exists_taper (hw : 0 < w) (hw' : w < 1/32) : Nonempty (Taper w) := by
  obtain ⟨_,φ,_,hs,hl,hr,_,_,hc,hm,hz,_⟩ :=
    Milton.Elastic.Frame.tile_taper (w := 3*w) (by linarith) (by linarith)
  rw [show 2*(3*w) = 6*w by ring] at hr hc
  refine ⟨⟨hw,φ,fun t => φ (16*t+9*w/2),hs,?_,hl,hr,hc,hm,hz,?_,?_⟩⟩
  · exact hs.comp (show ContDiff ℝ ∞ (fun t : ℝ => 16*t+9*w/2) by fun_prop)
  · exact fun t ht => hl _ (by linarith)
  · exact fun t ht => hr _ (by linarith)

variable (D : Taper w)

def down (t : ℝ) : ℝ := 1 - D.φ (-t) - D.θ t
def up (t : ℝ) : ℝ := D.θ t - D.φ t
def lo (t : ℝ) : ℝ := deriv D.φ (-t)
def hi (t : ℝ) : ℝ := deriv D.φ t
def dc (t : ℝ) : ℝ := deriv D.θ t

theorem down_smooth : ContDiff ℝ ∞ D.down :=
  (contDiff_const.sub (D.φs.comp contDiff_id.neg)).sub D.θs

theorem up_smooth : ContDiff ℝ ∞ D.up := D.θs.sub D.φs

theorem hi_smooth : ContDiff ℝ ∞ D.hi := (contDiff_infty_iff_deriv.mp D.φs).2
theorem lo_smooth : ContDiff ℝ ∞ D.lo := D.hi_smooth.comp contDiff_id.neg
theorem dc_smooth : ContDiff ℝ ∞ D.dc := (contDiff_infty_iff_deriv.mp D.θs).2

theorem deriv_down (t : ℝ) : deriv D.down t = D.lo t - D.dc t := by
  have h : HasDerivAt (fun s => D.φ (-s)) (deriv D.φ (-t) * (-1)) t :=
    ((contDiff_infty_iff_deriv.mp D.φs).1 (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg
  rw [show deriv D.down t = 0 - deriv D.φ (-t) * (-1) - deriv D.θ t from
    (((hasDerivAt_const t (1:ℝ)).sub h).sub
      ((contDiff_infty_iff_deriv.mp D.θs).1 t).hasDerivAt).deriv]
  unfold lo dc
  ring

theorem deriv_up (t : ℝ) : deriv D.up t = D.dc t - D.hi t :=
  (((contDiff_infty_iff_deriv.mp D.θs).1 t).hasDerivAt.sub
    ((contDiff_infty_iff_deriv.mp D.φs).1 t).hasDerivAt).deriv

theorem down_mem (h : D.down t ≠ 0) : t ∈ Icc (-6*w) (6*w) := by
  have hw := D.pos
  constructor
  · by_contra! ht
    exact h (by rw [down,D.φr _ (by linarith),D.θl _ (by linarith)]; ring)
  · by_contra! ht
    exact h (by rw [down,D.φl _ (by linarith),D.θr _ (by linarith)]; ring)

theorem up_mem (h : D.up t ≠ 0) : t ∈ Icc (-6*w) (6*w) := by
  have hw := D.pos
  constructor
  · by_contra! ht
    exact h (by rw [up,D.φl _ (by linarith),D.θl _ (by linarith),sub_self])
  · by_contra! ht
    exact h (by rw [up,D.φr _ (by linarith),D.θr _ (by linarith),sub_self])

theorem hi_mem (h : D.hi t ≠ 0) : t ∈ Icc (3*w) (6*w) :=
  D.φsupp (subset_tsupport _ h)

theorem lo_mem (h : D.lo t ≠ 0) : t ∈ Icc (-6*w) (-3*w) := by
  obtain ⟨h₁,h₂⟩ := D.hi_mem (t := -t) h
  exact ⟨by linarith,by linarith⟩

theorem dc_mem (h : D.dc t ≠ 0) : t ∈ Icc (-1/8*w) (1/8*w) := by
  constructor
  · by_contra! ht
    have e : D.θ =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds (show t < -w/8 by linarith)).mono fun s hs => D.θl s (le_of_lt hs)
    exact h (by rw [dc,e.deriv_eq,deriv_const])
  · by_contra! ht
    have e : D.θ =ᶠ[𝓝 t] fun _ => 1 :=
      (lt_mem_nhds (show w/8 < t by linarith)).mono fun s hs => D.θr s (le_of_lt hs)
    exact h (by rw [dc,e.deriv_eq,deriv_const])

theorem at_lower (hr : r ≤ w/16) (ht : |t + w/2| ≤ r) :
    D.down t = 1 ∧ D.up t = 0 := by
  have hw := D.pos
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  simp [down,up,D.θl t (by linarith),D.φl t (by linarith),D.φl (-t) (by linarith)]

theorem at_upper (hr : r ≤ w/16) (ht : |t - w/2| ≤ r) :
    D.down t = 0 ∧ D.up t = 1 := by
  have hw := D.pos
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  simp [down,up,D.θr t (by linarith),D.φl t (by linarith),D.φl (-t) (by linarith)]

theorem hi_compact : HasCompactSupport D.hi :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) D.φsupp

theorem lo_compact : HasCompactSupport D.lo :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ h => D.lo_mem h) isClosed_Icc)

theorem lo_mass : (∫ t, D.lo t) = 1 :=
  (integral_neg_eq_self (deriv D.φ) volume).trans D.φmass

theorem lo_moment : (∫ t, t * D.lo t) = 0 := by
  rw [← integral_neg_eq_self (fun t => t * D.lo t) volume]
  simp only [lo,neg_neg,neg_mul,integral_neg,D.φmom,neg_zero]

end Taper
end Milton.P9.PressureSweep
