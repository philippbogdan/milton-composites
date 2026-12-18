import Milton.Common.Certificates.RodProfile
import Milton.P11.Primitive

/-!
Transverse pressure profiles for straight joints. Two such profiles have
the same mass and first moment. Their difference therefore has a compactly
supported second primitive, with bounds independent of the subdivision.
-/
noncomputable section
namespace Milton.P9.Joint
open MeasureTheory Set Filter Topology
open scoped ContDiff

structure Pressure (B : ℝ) (p : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  support : tsupport p ⊆ Ioo (-1) 1
  mass : (∫ t, p t) = 1
  first : (∫ t, t * p t) = 0
  bound : ∀ t, |p t| ≤ B

structure Jet (C : ℝ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  value : ∀ t, |h t| ≤ C
  slope : ∀ t, |deriv h t| ≤ C
  curvature : ∀ t, |deriv (deriv h) t| ≤ C

variable {p q : ℝ → ℝ} {B : ℝ}

theorem smooth_deriv (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (deriv p) :=
  (contDiff_infty_iff_deriv.mp hp).2

theorem compact_of_support (ht : tsupport p ⊆ Ioo (-1) 1) : HasCompactSupport p :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (ht.trans Ioo_subset_Icc_self)

theorem margin {S : Set ℝ} (hc : IsCompact S) (hs : S ⊆ Ioo (-1) 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ S ⊆ Ioo (-r) r := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1/2,by norm_num,by norm_num,by simp [h]⟩
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn h continuous_abs.continuousOn
  have hx' : |x| < 1 := abs_lt.mpr (hs hx)
  obtain ⟨r,hr,hr'⟩ := exists_between hx'
  exact ⟨r,lt_of_le_of_lt (abs_nonneg x) hr,hr',
    fun _ hy => abs_lt.mp (lt_of_le_of_lt (hmax hy) hr)⟩

theorem pressure_exists (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1) 1)
    (hm : (∫ t, p t) = 1) (hz : (∫ t, t*p t) = 0) :
    ∃ B : ℝ, 0 < B ∧ Pressure B p := by
  obtain ⟨K,hK⟩ := (compact_of_support ht).exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hs,ht,hm,hz,fun t => ?_⟩
  by_cases h : t ∈ tsupport p
  · exact (show |p t| ≤ K by simpa [Real.norm_eq_abs] using hK t h).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport h,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem Pressure.mono {A : ℝ} (hp : Pressure B p) (h : B ≤ A) : Pressure A p :=
  { hp with bound := fun t => (hp.bound t).trans h }

theorem Pressure.integrable (hp : Pressure B p) :
    Integrable p ∧ Integrable (fun t => t * p t) :=
  ⟨hp.smooth.continuous.integrable_of_hasCompactSupport (compact_of_support hp.support),
   (continuous_id.mul hp.smooth.continuous).integrable_of_hasCompactSupport
     (compact_of_support hp.support).mul_left⟩

open Milton.P11.Profile in
theorem primitive (hb : 0 < B) (hp : Pressure B p) (hq : Pressure B q) :
    ∃ H : ℝ → ℝ, Jet (804*B) H ∧ tsupport H ⊆ Ioo (-1) 1 ∧
      deriv (deriv H) = fun t => q t - p t := by
  let D := fun t => q t - p t
  have hs : ContDiff ℝ ∞ D := hq.smooth.sub hp.smooth
  have hD : ∀ t, |D t| ≤ 2*B := fun t =>
    (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hq.bound t) (hp.bound t))
  have hi : (∫ t, D t) = 0 := by
    unfold D
    rw [integral_sub hq.integrable.1 hp.integrable.1,hq.mass,hp.mass,sub_self]
  have hi' : (∫ t, t*D t) = 0 := by
    unfold D
    simp only [mul_sub]
    rw [integral_sub hq.integrable.2 hp.integrable.2,hq.first,hp.first,sub_self]
  have ht : tsupport D ⊆ Ioo (-1) 1 :=
    (tsupport_sub q p).trans (union_subset hq.support hp.support)
  obtain ⟨r,hr,hr',hu⟩ := margin (compact_of_support ht) ht
  have hout (t : ℝ) (h : t ∉ Ioo (-r) r) : D t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => h (hu h'))
  have hnot (t : ℝ) (h : t ∉ Ioc (-r) r) : D t = 0 := hout t (fun he => h ⟨he.1,he.2.le⟩)
  have hm : (∫ t in -r..r, D t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero hnot,hi]
  have hm' : (∫ t in -r..r, t * D t) = 0 := by
    have hz (t : ℝ) (h : t ∉ Ioc (-r) r) : t * D t = 0 := by rw [hnot t h,mul_zero]
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero hz,hi']
  have hc : (∫ t in -r..r, |D t|) ≤ 201*B := by
    have h : ‖∫ t in -r..r, |D t|‖ ≤ 2*B*|r- -r| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      simpa [Real.norm_eq_abs] using hD t
    rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r- -r)] at h
    exact (le_abs_self _).trans (h.trans (by nlinarith))
  have hh := deriv_twice (-r) hs.continuous
  have hd := deriv_prim (-r) hs.continuous
  refine ⟨twice (-r) D,⟨smooth_twice _ hs,?_,?_,?_⟩,?_,by rw [hh,hd]⟩
  · exact twice_bound (by linarith) hs hout hm hm' hb hc
  · rw [hh]
    exact fun t => (prim_bound hs.continuous hout hm hb hc t).trans (by linarith)
  · rw [hh,hd]
    exact fun t => (hD t).trans (by linarith)
  · have hss : Function.support (twice (-r) D) ⊆ Icc (-r) r := by
      intro t ht'
      by_contra he
      exact ht' (twice_zero hs.continuous hout hm hm' t (fun h => he (Ioo_subset_Icc_self h)))
    exact (closure_minimal hss isClosed_Icc).trans
      (fun _ h => ⟨lt_of_lt_of_le (neg_lt_neg hr') h.1, lt_of_le_of_lt h.2 hr'⟩)

end Milton.P9.Joint
