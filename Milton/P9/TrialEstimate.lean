import Milton.P9.Trials
import Milton.Common.SmoothElastic
import Milton.Common.PeriodicPrimitive
import Milton.P8.PatchFacts

/-!
# From smooth fields on one frame to the porous-frame interface

Choose a sublevel set of the common trial strain, with a level whose
measure is zero. All equilibrium stresses are supported there. The core
occupies all but δ of the period and is shared by every trial.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

variable {d : ℕ} {L : Lattice d} {e : V d} {K : Set (X d)}
  {w : X d → X d} {B δ : ℝ}

theorem regular_sublevel {μ : Measure (X d)} [IsProbabilityMeasure μ]
    {g : X d → ℝ} (hg : Continuous g) (B : ℝ) :
    ∃ t : ℝ, B < t ∧ t < B+1 ∧ μ (frontier {x | g x < t}) = 0 := by
  let S (r : ℝ) := {x | g x = r}
  let a (r : ℝ) := (S r).indicator (fun _ => (1:ℝ))
  have hm (r) : MeasurableSet (S r) := (isClosed_eq hg continuous_const).measurableSet
  have hi (r) : Integrable (a r) μ := (integrable_const _).indicator (hm r)
  have he (r) : μ.real (S r) = ∫ x, a r x ∂μ := by
    unfold a
    rw [integral_indicator (hm r),setIntegral_const,smul_eq_mul,mul_one]
  have hs : Summable (fun r => μ.real (S r)) := by
    apply summable_of_sum_le (c := 1) (fun _ => measureReal_nonneg)
    intro s
    simp_rw [he]
    rw [← integral_finsetSum s (fun r _ => hi r)]
    have hb (x : X d) : (∑ r ∈ s, a r x) ≤ 1 := by
      classical
      have hz (r) (_ : r ∈ s) (hr : r ≠ g x) : a r x = 0 :=
        indicator_of_notMem (show x ∉ S r from Ne.symm hr) _
      by_cases hx : g x ∈ s
      · rw [Finset.sum_eq_single_of_mem (g x) hx hz]
        exact le_of_eq (indicator_of_mem (show x ∈ S (g x) from rfl) _)
      · rw [Finset.sum_eq_zero (fun r hr => hz r hr (by grind))]
        exact zero_le_one
    have hl := integral_mono (integrable_finsetSum s (fun r _ => hi r))
      (integrable_const (1:ℝ)) (fun x => hb x)
    simpa using hl
  have hn : (Ioo B (B+1) \ Function.support (fun r => μ.real (S r))).Nonempty := by
    by_contra hn
    have hsub : Ioo B (B+1) ⊆ Function.support (fun r => μ.real (S r)) :=
      fun x hx => by_contra fun h => hn ⟨x,hx,h⟩
    have h0 := (hs.countable_support.mono hsub).measure_zero volume
    simp [Real.volume_Ioo] at h0
  obtain ⟨t,ht,ht'⟩ := hn
  have hzero : μ (S t) = 0 := (measureReal_eq_zero_iff).mp (not_not.mp ht')
  refine ⟨t,ht.1,ht.2,measure_mono_null ?_ hzero⟩
  have hc : closure {x | g x < t} ⊆ {x | g x ≤ t} :=
    closure_minimal (fun x h => show g x ≤ t from (show g x < t from h).le) (isClosed_le hg continuous_const)
  have ho : IsOpen {x | g x < t} := isOpen_lt hg continuous_const
  intro x hx
  refine le_antisymm (hc hx.1) (not_lt.mp ?_)
  intro h
  exact hx.2 (by rw [ho.interior_eq]; exact h)

theorem cost_outside {μ : Measure (X d)} [IsProbabilityMeasure μ]
    (hk : MeasurableSet K) (hδ : 1 - δ ≤ μ.real K) {C : ℝ} (hc : 0 ≤ C)
    {f : X d → ℝ} (hi : Integrable f μ) (hz : ∀ x ∈ K, f x = 0)
    (hb : ∀ᵐ x ∂μ, f x ≤ C) : (∫ x, f x ∂μ) ≤ δ * C := by
  have he : (∫ x in Kᶜ, f x ∂μ) = ∫ x, f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (not_not.mp hx))
  rw [← he]
  apply (integral_mono_ae hi.integrableOn (integrable_const C)
    (ae_restrict_of_ae hb)).trans
  rw [setIntegral_const, smul_eq_mul,measureReal_compl₀ hk.nullMeasurableSet]
  apply mul_le_mul_of_nonneg_right _ hc
  simp only [probReal_univ]
  linarith

theorem trialStrain_continuous (hw : ContDiff ℝ ∞ w) :
    Continuous (trialStrain e w) :=
  continuous_const.add ((symMap d).continuous.comp (continuous_jac (hw.of_le (by simp))))

theorem trialStrain_periodic (hw : ContDiff ℝ ∞ w) (hp : periodic L w) :
    periodic L (trialStrain e w) := by
  intro n x
  simp only [trialStrain, periodic_jac (hw.of_le (by simp)) hp n x]

theorem Trial.porous (h : Trial e B δ L K w) (hB : 0 ≤ B) {ε : ℝ}
    (hd : δ ≤ ε) (he : δ * (B+1)^2 ≤ ε) :
    ∃ c, PorousFrame e ε c K := by
  let := probability_period L
  let z := trialStrain e w
  have hc : Continuous z := trialStrain_continuous h.smooth
  obtain ⟨t,ht,ht',hr⟩ := regular_sublevel (μ := periodMeasure L) hc.norm B
  let S := {x | ‖z x‖ < t}
  have ho : IsOpen S := isOpen_lt hc.norm continuous_const
  let c : Cell d := ⟨L,S,ho.measurableSet.nullMeasurableSet,
    fun n x => by simp only [S,mem_ofPred_eq,z,trialStrain_periodic h.smooth h.per n x]⟩
  refine ⟨c,hr,h.openK,h.inside,?_,(sub_le_sub_left hd 1).trans h.large,?_,?_⟩
  · intro x hx
    change ‖z x‖ < t
    rw [show z x = 0 from h.zero x hx,norm_zero]
    exact hB.trans_lt ht
  · have hz : strain c e z := strain_smooth c e (h.smooth.of_le (by simp)) h.per
    refine ⟨z,hz,Eventually.of_forall fun x hx => h.zero x hx,?_⟩
    let f := S.indicator (fun x => ‖z x‖^2)
    have hi : Integrable f c.avg := (hz.1.2.1.norm.integrable_sq).indicator ho.measurableSet
    rw [show c.solid = S from rfl, ← integral_indicator ho.measurableSet]
    refine (cost_outside h.openK.measurableSet h.large (sq_nonneg (B+1)) hi ?_ ?_).trans he
    · intro x hx
      simp [f,show z x = 0 from h.zero x hx]
    · filter_upwards with x
      by_cases hx : x ∈ S
      · rw [show f x = ‖z x‖^2 from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_lt hx) ht'.le) _
      · rw [show f x = 0 from indicator_of_notMem hx _]
        exact sq_nonneg _
  · intro H hH
    obtain ⟨y,hs,hp,hm,hd,hk,hb,hz⟩ := h.recover H hH
    have hy : stress c H y := stress_smooth c H hs hp hm hd
    refine ⟨y,⟨hy,Eventually.of_forall fun x hx => by_contra fun h' =>
      hx (show ‖z x‖ < t from (hz x h').trans_lt ht)⟩,
      Eventually.of_forall fun x hx => hk x hx,?_⟩
    have hi : Integrable (fun x => ‖y x - H‖^2) c.avg :=
      (hy.1.2.1.sub (memLp_const H)).norm.integrable_sq
    refine (cost_outside h.openK.measurableSet h.large
      (mul_nonneg (sq_nonneg (B+1)) (sq_nonneg ‖H‖)) hi ?_ ?_).trans ?_
    · intro x hx
      simp [hk x hx]
    · filter_upwards with x
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [add_mul,one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem TrialAvailable.porous (h : TrialAvailable e) (ε : ℝ) (hε : 0 < ε) :
    ∃ c K, PorousFrame e ε c K := by
  obtain ⟨B,hB,h⟩ := h
  let δ := min ε (ε / (B+1)^2)
  have hp : 0 < (B+1)^2 := by positivity
  obtain ⟨L,K,w,ht⟩ := h δ (lt_min hε (div_pos hε hp))
  obtain ⟨c,hc⟩ := ht.porous hB (min_le_left _ _) ((le_div_iff₀ hp).mp (min_le_right _ _))
  exact ⟨c,K,hc⟩

end Milton.P9
