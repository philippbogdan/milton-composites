import Milton.Common.Periodic.Polynomial
import Milton.Common.Periodic.Character
import Milton.Common.Periodic.Symbol
import Milton.Common.LayerTrial
import Mathlib.Tactic.Module

/-! A jump satisfying the polarization constraint can be put across
any measurable collection of parallel slabs. Centering the approximant
fixes its mean and can only reduce the scalar squared error. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory UnitAddTorus Set
open scoped Classical
attribute [local instance] circle_haar

variable {d : ℕ} {K : Lattice d} {k : Frequency d} {σ : Sign} {F G : V d}

theorem frequency_zsmul (K : Lattice d) (m : ℤ) (k : Frequency d) :
    frequency K (m • k) = (m:ℝ) • frequency K k := by
  simp only [frequency, ← map_smul]
  congr 1
  funext i
  simp

theorem continuous_circlePhase (k : Frequency d) : Continuous (circlePhase k) :=
  continuous_pi fun _ => continuous_dotCircle k

private theorem int_phase {f : T 1 → ℝ} (hf : f ∈ trigs 1) (k : Frequency d) :
    Integrable (fun x => f (circlePhase k x)) volume :=
  ((trig_continuous hf).comp (continuous_circlePhase k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem phase_trial (hk : k ≠ 0) (h : symbol σ (frequency K k) F)
    {f : T 1 → ℝ} (hf : f ∈ trigs 1) :
    trial K σ ((∫ x, f (circlePhase k x)) • F) (fun x => f (circlePhase k x) • F) := by
  apply trig_induction (P := fun g => trial K σ ((∫ x, g (circlePhase k x)) • F)
    (fun x => g (circlePhase k x) • F)) hf
  · intro m b
    simp_rw [mode_circlePhase]
    by_cases hm : m 0 = 0
    · simp only [hm, zero_smul, mode, mFourier_zero, ContinuousMap.one_apply]
      rw [integral_const]
      simpa using trial_const K σ ((if b then (1:ℂ).im else (1:ℂ).re) • F)
    have hmk := smul_ne_zero hm hk
    rw [integral_mode hmk, zero_smul, trial_zero_iff]
    exact mem_modes_single hmk (by
      rw [frequency_zsmul, symbol_smul_iff (by exact_mod_cast hm : (m 0:ℝ) ≠ 0)]
      exact h) b
  · simp only [Pi.zero_apply, integral_zero, zero_smul]
    exact trial_const _ _ _
  · intro f g hf hg h₁ h₂
    simp only [Pi.add_apply, integral_add (int_phase hf k) (int_phase hg k), add_smul]
    exact h₁.add h₂
  · intro r f _ h₁
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_smul]
    exact h₁.smul r

theorem centered_sq_le {u : T d → ℝ} (hu : MemLp u 2 volume) :
    (∫ x, (u x - ∫ t, u t)^2) ≤ ∫ x, (u x)^2 := by
  let c := ∫ t, u t
  have he (x : T d) : (u x - c)^2 = (u x)^2 - (2*c) * u x + c^2 := by ring
  have hi := (hu.integrable (by norm_num)).const_mul (2*c)
  change (∫ x, (u x - c)^2) ≤ _
  simp_rw [he]
  have hi' : Integrable (fun x => (u x)^2 - (2*c) * u x) volume :=
    hu.integrable_sq.sub hi
  rw [integral_add hi' (integrable_const _),
    integral_sub hu.integrable_sq hi, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  change _ - (2*c) * c + c^2 ≤ _
  nlinarith [sq_nonneg c]

theorem slabTrial (hk : k ≠ 0)
    (hs : symbol σ (frequency (cube d) k) (F-G))
    {S : Set UnitAddCircle} (hS : MeasurableSet S)
    {t : ℝ} (ht : volume.real S = t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z, trial (cube d) σ (t • F + (1-t) • G) z ∧
      (∫ x, ‖(if dotCircle k x ∈ S then F else G) - z x‖ ^ 2) < δ := by
  let u : T 1 → ℝ := fun y => if y 0 ∈ S then 1 else 0
  have hu : MemLp u 2 volume :=
    MemLp.piecewise (hS.preimage (measurable_pi_apply 0)).nullMeasurableSet
      (memLp_const _) (memLp_const _)
  have hden : 0 < ‖F-G‖^2 + 1 := by positivity
  obtain ⟨f,hf,he⟩ := trig_approx hu (div_pos hδ hden)
  let g := f ∘ circlePhase k
  let a := ∫ x, g x
  let e := (u - f) ∘ circlePhase k
  have hp := mp_circlePhase hk
  have hm : MemLp e 2 volume := (hu.sub (trig_memLp hf)).comp_measurePreserving hp
  have he' : (∫ x, e x ^ 2) < δ / (‖F-G‖^2 + 1) := by
    have hi := (hu.sub (trig_memLp hf)).integrable_sq
    have heq : (∫ x, e x ^ 2) = ∫ x, (u x - f x)^2 := by
      have hm' : AEStronglyMeasurable (fun t => (u t - f t)^2)
          (volume.map (circlePhase k)) := by rw [hp.map_eq]; exact hi.1
      exact (integral_map hp.measurable.aemeasurable hm').symm.trans (by rw [hp.map_eq])
    exact heq.trans_lt he
  have hi : (∫ x, u (circlePhase k x)) = t := by
    change (∫ x, (dotCircle k ⁻¹' S).indicator (1 : T d → ℝ) x) = _
    rw [integral_indicator_one (hS.preimage (mp_dotCircle hk).measurable),
      (mp_dotCircle hk).measureReal_preimage hS.nullMeasurableSet, ht]
  have ha : (∫ x, e x) = t - a := by
    change (∫ x, u (circlePhase k x) - f (circlePhase k x)) = _
    have hui : Integrable (fun x => u (circlePhase k x)) volume :=
      (hu.comp_measurePreserving hp).integrable (by norm_num)
    rw [integral_sub hui (int_phase hf k), hi]
    rfl
  let z : Wave d := fun x => g x • (F-G) + ((t-a) • (F-G) + G)
  have hz := (phase_trial hk hs hf).add (trial_const (cube d) σ ((t-a) • (F-G) + G))
  change trial (cube d) σ (a • (F-G) + ((t-a) • (F-G) + G)) z at hz
  rw [show a • (F-G) + ((t-a) • (F-G) + G) = t • F + (1-t) • G by module] at hz
  refine ⟨z, hz, ?_⟩
  have hEq (x : T d) :
      ‖(if dotCircle k x ∈ S then F else G) - z x‖^2 =
        (e x - ∫ y, e y)^2 * ‖F-G‖^2 := by
    have h : (if dotCircle k x ∈ S then F else G) - z x =
        (e x - ∫ y, e y) • (F-G) := by
      rw [ha]
      change _ - (g x • (F-G) + ((t-a) • (F-G) + G)) =
        (((if dotCircle k x ∈ S then 1 else 0) - g x) - (t-a)) • (F-G)
      split <;> module
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hEq]
  rw [integral_mul_const]
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hden).mp he')
  exact mul_le_mul (centered_sq_le hm) (by linarith) (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem slabDensity (d : ℕ) : SlabDensity d :=
  fun _ _ _ _ hk hs _ hS _ ht _ hδ => slabTrial hk hs hS ht hδ

end Milton.Bounds
