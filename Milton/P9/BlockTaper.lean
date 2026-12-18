import Milton.P9.BlockProduct
import Milton.P9.BlockForce
import Milton.Common.Certificates.TileTaper
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Build the ideal pressures from the signed smooth taper. In the normal
direction the reflected derivative has first moment exactly M. In
each tangential direction the mass-one tile has first moment k+1/2.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {C w : ℝ} {φ : ℝ → ℝ} {q : Fin M → ℝ → ℝ}

def cutoff (M : ℕ) (φ : ℝ → ℝ) (t : ℝ) := φ t + φ ((M:ℝ)-t) - 1

def normal (M : ℕ) (s : Bool) (φ : ℝ → ℝ) (t : ℝ) := deriv φ (depth M s t)

def ideal (s : Bool) (φ : ℝ → ℝ) (q : Fin M → ℝ → ℝ) : FacePressure d M :=
  fun i k => product (factors (normal M s φ) q i k)

structure Ramp (w C : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  low : ∀ t ≤ w, φ t = 0
  high : ∀ t ≥ 2*w, φ t = 1
  bound : ∀ t, |φ t| ≤ C
  slope : Profile C 0 (deriv φ)
  inside : tsupport (deriv φ) ⊆ Icc w (2*w)

structure Rows (w C : ℝ) (φ : ℝ → ℝ) (q : Fin M → ℝ → ℝ) : Prop where
  partition : ∀ t, ∑ l, q l t = cutoff M φ t
  profile : ∀ l, Profile C ((l.val:ℝ)+1/2) (q l)
  inside : ∀ l, tsupport (q l) ⊆
    Icc w ((M:ℝ)-w) ∩ Icc (l.val:ℝ) ((l.val:ℝ)+1+2*w)

theorem ramp_exists (hw : 0 < w) (hw' : w < 1/64) :
    ∃ (C : ℝ) (φ : ℝ → ℝ), 0 < C ∧ Ramp w C φ ∧
      ∀ M : ℕ, 0 < M → ∃ q : Fin M → ℝ → ℝ, Rows w C φ q := by
  obtain ⟨C,φ,hC,hs,hl,hh,hv,hb,hi,hm,hf,ht⟩ := Frame.tile_taper hw (by linarith)
  refine ⟨C,φ,hC,⟨hs,hl,hh,hv,⟨(contDiff_infty_iff_deriv.mp hs).2,hb,hm,hf⟩,hi⟩,?_⟩
  intro M hM
  obtain ⟨q,hq,h⟩ := ht M hM
  exact ⟨q,hq,fun l => ⟨(h l).1,(h l).2.2.1,(h l).2.2.2.1,(h l).2.2.2.2⟩,
    fun l => (h l).2.1⟩

theorem integral_reflect (f : ℝ → ℝ) (a : ℝ) :
    (∫ t, f (a-t)) = ∫ t, f t :=
  (integral_neg_eq_self (fun t => f (a+t)) volume).trans (integral_add_left_eq_self f a)

theorem Ramp.normal_profile (h : Ramp w C φ) (M : ℕ) (s : Bool) :
    Profile C (plane M s) (normal M s φ) := by
  cases s with
  | false => exact h.slope
  | true =>
    have hc : HasCompactSupport (deriv φ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.inside
    have hi := h.slope.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    refine ⟨h.slope.smooth.comp (contDiff_const.sub contDiff_id),fun t => h.slope.bound _,
      (integral_reflect (deriv φ) (M:ℝ)).trans h.slope.mass,?_⟩
    have hv := integral_reflect (fun t => ((M:ℝ)-t) * deriv φ t) (M:ℝ)
    simp only [sub_sub_cancel] at hv
    change (∫ t, t * deriv φ ((M:ℝ)-t)) = M
    rw [hv]
    simp_rw [sub_mul]
    have hj : Integrable (fun t : ℝ => t * deriv φ t) :=
      (continuous_id.mul h.slope.smooth.continuous).integrable_of_hasCompactSupport hc.mul_left
    rw [integral_sub (hi.const_mul _) hj,integral_const_mul,h.slope.mass,h.slope.first,
      sub_zero,mul_one]

theorem Rows.factor_profile (h : Rows w C φ q) (hr : Ramp w C φ)
    (s : Bool) (i : Fin d) (k : FaceTile M i) (j : Fin d) :
    Profile C (tileCenter i k (plane M s) j) (factors (normal M s φ) q i k j) := by
  by_cases hj : j = i
  · simpa [tileCenter,factors,hj] using hr.normal_profile M s
  · simpa [tileCenter,factors,hj] using h.profile (k ⟨j,hj⟩)

theorem Rows.ideal_support (h : Rows w C φ q) (hr : Ramp w C φ) (hm : Size M w)
    (s : Bool) (i : Fin d) (k : FaceTile M i) :
    tsupport (ideal s φ q i k) ⊆ spot w s i k := by
  apply closure_minimal _ (spot_closed _ _ _ _)
  intro x hx
  have hne (j : Fin d) : factors (normal M s φ) q i k j (x j) ≠ 0 :=
    fun hj => hx (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have ha : depth M s (x i) ∈ Icc w (6*w) := by
    have hu : deriv φ (depth M s (x i)) ≠ 0 := by simpa [factors,normal] using hne i
    have hp := hr.inside (subset_tsupport _ hu)
    exact ⟨hp.1,by linarith [hp.2,hm.pos]⟩
  have ht (j : Tangent i) :
      x j ∈ Icc w ((M:ℝ)-w) ∩ Icc ((k j).val:ℝ) (((k j).val:ℝ)+1+2*w) := by
    have hu : q (k j) (x j) ≠ 0 := by simpa [factors,j.property] using hne j
    exact h.inside _ (subset_tsupport _ hu)
  refine ⟨?_,ha,fun j => (ht j).2⟩
  intro j
  by_cases hj : j = i
  · subst j; exact depth_range hm ha
  · exact (ht ⟨j,hj⟩).1

theorem Rows.ready (h : Rows w C φ q) (hr : Ramp w C φ) (hm : Size M w) (s : Bool) :
    Ready w (C^d) s (ideal (d := d) s φ q) := by
  intro i k
  have hp := h.factor_profile hr s i k
  exact ⟨product_smooth fun j => (hp j).smooth,h.ideal_support hr hm s i k,
    product_bound fun j => (hp j).bound,product_mass hp,product_first hp⟩

theorem Ramp.cutoff_smooth (h : Ramp w C φ) (M : ℕ) : ContDiff ℝ ∞ (cutoff M φ) :=
  (h.smooth.add (h.smooth.comp (contDiff_const.sub contDiff_id))).sub contDiff_const

theorem Ramp.cutoff_bound (h : Ramp w C φ) (M : ℕ) (t : ℝ) :
    |cutoff M φ t| ≤ 2*C+1 := by
  refine (abs_sub _ _).trans ?_
  have ht := (abs_add_le _ _).trans (add_le_add (h.bound t) (h.bound ((M:ℝ)-t)))
  rw [abs_one]
  linarith

theorem Ramp.cutoff_inside (h : Ramp w C φ) (hm : Size M w) (t : ℝ)
    (ht : cutoff M φ t ≠ 0) : t ∈ Icc w ((M:ℝ)-w) := by
  constructor
  · by_contra! he
    exact ht (by rw [cutoff,h.low t he.le,h.high _ (by linarith [hm.large,hm.small])]; ring)
  · by_contra! he
    exact ht (by rw [cutoff,h.high t (by linarith [hm.large,hm.small]),h.low _ (by linarith)]; ring)

end Milton.P9.Central
