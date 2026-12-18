import Milton.Common.Periodic.Model

/-! Elementary finite-mode facts, including zero mean and the affine
operations needed to insert several fields on the same geometry. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory UnitAddTorus
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign} {F G : V d} {z y : Wave d}

def Sign.flip : Sign → Sign
  | .plus => .minus
  | .minus => .plus

@[simp] theorem Sign.flip_flip (σ : Sign) : σ.flip.flip = σ := by cases σ <;> rfl

theorem frequency_neg (K : Lattice d) (k : Frequency d) :
    frequency K (-k) = -frequency K k := by
  simp [frequency, ← map_neg, Pi.neg_def]

theorem symbol_neg {ν : X d} (h : symbol σ ν F) : symbol σ (-ν) F := by
  cases σ with
  | plus =>
    obtain ⟨a, ha⟩ := h
    exact ⟨-a, fun i j => by simp [ha i j]⟩
  | minus =>
    intro i
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (h i)

theorem mode_continuous (k : Frequency d) (b : Bool) : Continuous (mode k b) := by
  cases b
  · exact Complex.continuous_re.comp (mFourier k).continuous
  · exact Complex.continuous_im.comp (mFourier k).continuous

theorem integral_character {k : Frequency d} (hk : k ≠ 0) :
    (∫ x, mFourier k x) = 0 := by
  have h := orthonormal_mFourier.2 (Ne.symm hk)
  change ⟪mFourierLp 2 (0 : Frequency d), mFourierLp 2 k⟫_ℂ = 0 at h
  rw [L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [coeFn_mFourierLp 2 (0 : Frequency d), coeFn_mFourierLp 2 k]
    with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, mFourier_zero]
  simp

theorem integral_mode {k : Frequency d} (hk : k ≠ 0) (b : Bool) :
    (∫ x, mode k b x) = 0 := by
  have hi : Integrable (mFourier k) volume :=
    (mFourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  cases b
  · change (∫ x, Complex.reCLM (mFourier k x)) = 0
    rw [Complex.reCLM.integral_comp_comm hi, integral_character hk, map_zero]
  · change (∫ x, Complex.imCLM (mFourier k x)) = 0
    rw [Complex.imCLM.integral_comp_comm hi, integral_character hk, map_zero]

theorem mem_modes_single {k : Frequency d} (hk : k ≠ 0)
    (h : symbol σ (frequency K k) F) (b : Bool) :
    (fun x => mode k b x • F) ∈ modes K σ :=
  Submodule.subset_span ⟨k, b, F, hk, h, rfl⟩

theorem modes_induction {P : Wave d → Prop} (hz : z ∈ modes K σ)
    (hs : ∀ (k : Frequency d) (b : Bool) (F : V d),
      k ≠ 0 → symbol σ (frequency K k) F → P (fun x => mode k b x • F))
    (h₀ : P 0)
    (ha : ∀ (v w : Wave d), v ∈ modes K σ → w ∈ modes K σ → P v → P w → P (v+w))
    (hm : ∀ (r : ℝ) (v : Wave d), v ∈ modes K σ → P v → P (r • v)) :
    P z := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h₀ ha hm hz
  rintro _ ⟨k,b,F,hk,h,rfl⟩
  exact hs k b F hk h

theorem modes_continuous (hz : z ∈ modes K σ) : Continuous z := by
  apply modes_induction hz
  · exact fun k b F _ _ => (mode_continuous k b).smul continuous_const
  · exact continuous_zero
  · exact fun _ _ _ _ hv hw => hv.add hw
  · exact fun _ _ _ hv => continuous_const.smul hv

theorem modes_integrable (hz : z ∈ modes K σ) : Integrable z volume :=
  (modes_continuous hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem modes_integral (hz : z ∈ modes K σ) : (∫ x, z x) = 0 := by
  apply modes_induction (P := fun v => (∫ x, v x) = 0) hz
  · intro k b F hk _
    rw [integral_smul_const, integral_mode hk, zero_smul]
  · simp
  · intro v w hv hw h₁ h₂
    simp only [Pi.add_apply, integral_add (modes_integrable hv) (modes_integrable hw),
      h₁, h₂, zero_add]
  · intro r v _ h
    simp only [Pi.smul_apply, integral_smul, h, smul_zero]

theorem trial_iff {F : V d} : trial K σ F z ↔ z - (fun _ => F) ∈ modes K σ := Iff.rfl

theorem trial_const (K : Lattice d) (σ : Sign) (F : V d) :
    trial K σ F (fun _ => F) := by
  rw [trial_iff, sub_self]
  exact (modes K σ).zero_mem

theorem trial_zero_iff : trial K σ 0 z ↔ z ∈ modes K σ := by
  change z - (0 : Wave d) ∈ modes K σ ↔ _
  rw [sub_zero]

theorem trial.continuous (hz : trial K σ F z) : Continuous z := by
  have h := (modes_continuous hz).add (continuous_const (y := F))
  simpa using h

theorem trial.memLp (hz : trial K σ F z) : MemLp z 2 volume :=
  hz.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem trial.integral (hz : trial K σ F z) : (∫ x, z x) = F := by
  have h := modes_integral hz
  simp only [Pi.sub_apply, integral_sub (hz.memLp.integrable (by norm_num))
    (integrable_const F), sub_eq_zero] at h
  simpa using h

theorem trial.add (hz : trial K σ F z) (hy : trial K σ G y) : trial K σ (F + G) (z + y) := by
  change z + y - ((fun _ => F) + (fun _ => G) : Wave d) ∈ modes K σ
  rw [add_sub_add_comm]
  exact (modes K σ).add_mem hz hy

theorem trial.sub (hz : trial K σ F z) (hy : trial K σ G y) : trial K σ (F - G) (z - y) := by
  change z - y - ((fun _ => F) - (fun _ => G) : Wave d) ∈ modes K σ
  rw [sub_sub_sub_comm]
  exact (modes K σ).sub_mem hz hy

theorem trial.smul (hz : trial K σ F z) (r : ℝ) : trial K σ (r • F) (r • z) := by
  change r • z - r • (fun _ => F : Wave d) ∈ modes K σ
  rw [← smul_sub]
  exact (modes K σ).smul_mem _ hz

end Milton.Bounds
