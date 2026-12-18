import Milton.Common.Periodic.ApproxModes
import Milton.Common.Periodic.Polynomial
import Milton.Common.LayerTrial

/-! Cut an oscillatory admissible trial by an arbitrary measurable set.
First use a scalar trigonometric polynomial as cutoff. Its finitely many
frequency shifts preserve the symbol in the limit. On returning to a
measurable cutoff one only needs boundedness of this fixed trial. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Filter Set
open scoped Classical

variable {d : ℕ} {σ : Sign} {z : Wave d}

theorem uniform_times_mode (hz : z ∈ modes (cube d) σ) (l : Frequency d) (c : Bool) :
    UniformModes σ (fun n x => mode l c x • z (n • x)) := by
  apply modes_induction (P := fun v => UniformModes σ
    (fun n x => mode l c x • v (n • x))) hz
  · exact fun _ b _ hk hs => uniform_modulated hk hs b l c
  · simp only [Pi.zero_apply, smul_zero]
    exact UniformModes.zero d σ
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, smul_add]
    exact hu.add hv
  · intro r u _ hu
    simp only [Pi.smul_apply, smul_comm (mode l c _) r]
    exact hu.smul r

theorem uniform_times_polynomial (hz : z ∈ modes (cube d) σ)
    {f : T d → ℝ} (hf : f ∈ trigs d) :
    UniformModes σ (fun n x => f x • z (n • x)) := by
  apply trig_induction (P := fun g => UniformModes σ (fun n x => g x • z (n • x))) hf
  · exact uniform_times_mode hz
  · simp only [Pi.zero_apply, zero_smul]
    exact UniformModes.zero d σ
  · intro f g _ _ hu hv
    simp only [Pi.add_apply, add_smul]
    exact hu.add hv
  · intro r f _ hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    exact hu.smul r

theorem waveErr_le_uniform {v : Wave d} (hz : MemLp z 2 volume) (hv : MemLp v 2 volume)
    {ε : ℝ} (he : ∀ x, ‖z x - v x‖ ≤ ε) : waveErr z v ≤ ε^2 := by
  refine (integral_mono (wave_square_integrable (hz.sub hv)) (integrable_const (ε^2))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (he x) 2)).trans_eq ?_
  simp

private theorem cutoff_bound {A : Set (T d)} {f : T d → ℝ}
    (hu : MemLp (fun x => if x ∈ A then (1:ℝ) else 0) 2 volume)
    (hf : f ∈ trigs d) (hz : Continuous z)
    (hcut : MemLp (fun x => if x ∈ A then z x else 0) 2 volume)
    {B : ℝ} (hb : ∀ x, ‖z x‖ ≤ B) :
    waveErr (fun x => if x ∈ A then z x else 0) (fun x => f x • z x) ≤
      (∫ x, ((if x ∈ A then (1:ℝ) else 0) - f x)^2) * B^2 := by
  have hm : MemLp (fun x => f x • z x) 2 volume :=
    ((trig_continuous hf).smul hz).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← integral_mul_const]
  refine integral_mono (wave_square_integrable (hcut.sub hm))
    ((hu.sub (trig_memLp hf)).integrable_sq.mul_const _) ?_
  intro x
  have he : (if x ∈ A then z x else 0) - f x • z x =
      ((if x ∈ A then (1:ℝ) else 0) - f x) • z x := by
    rw [sub_smul]
    split <;> simp
  dsimp only
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) (sq_nonneg _)

theorem localizeTrial {A : Set (T d)} (hA : MeasurableSet A)
    (hv : trial (cube d) σ 0 z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ w, trial (cube d) σ 0 w ∧
      (∫ x, ‖(if x ∈ A then z (n • x) else 0) - w x‖ ^ 2) < δ := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuous.continuousOn
  let u : T d → ℝ := fun x => if x ∈ A then 1 else 0
  have hu : MemLp u 2 volume :=
    MemLp.piecewise hA.nullMeasurableSet (memLp_const _) (memLp_const _)
  have hden : 0 < B^2 + 1 := by positivity
  have hq : 0 < δ/4 := by positivity
  obtain ⟨f,hf,he⟩ := trig_approx hu (div_pos hq hden)
  have hmain := uniform_times_polynomial (trial_zero_iff.mp hv) hf
  filter_upwards [hmain _ (Real.sqrt_pos.mpr hq)] with n hn
  obtain ⟨w,hw,hclose⟩ := hn
  have ht := trial_zero_iff.mpr hw
  let v : Wave d := fun x => z (n • x)
  have hc : Continuous v := hv.continuous.comp (continuous_id.nsmul n)
  have hcut : MemLp (fun x => if x ∈ A then v x else 0) 2 volume :=
    MemLp.piecewise hA.nullMeasurableSet
      (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (memLp_const _)
  have hm : MemLp (fun x => f x • v x) 2 volume :=
    ((trig_continuous hf).smul hc).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : waveErr (fun x => if x ∈ A then v x else 0) (fun x => f x • v x) < δ/4 := by
    refine (cutoff_bound hu hf hc hcut (fun x => hB (n • x) (mem_univ _))).trans_lt ?_
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hden).mp he)
    exact mul_le_mul_of_nonneg_left (by linarith) (integral_nonneg fun _ => sq_nonneg _)
  have h₂ := (waveErr_le_uniform hm ht.memLp hclose).trans_eq (Real.sq_sqrt hq.le)
  exact ⟨w,ht,(waveErr_trans hcut hm ht.memLp).trans_lt (by linarith)⟩

theorem localDensity (d : ℕ) : LocalDensity d :=
  fun _ _ _ hA hv _ hδ => localizeTrial hA hv hδ

end Milton.Bounds
