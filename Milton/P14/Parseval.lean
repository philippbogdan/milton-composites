import Milton.P14.Normal

/-!
Parseval transfers the signed symbol estimate to fluctuations with zero mean.
The two real parts of each character are counted at both opposite frequencies.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign} {z : Wave d}

def co (z : Wave d) (k : Frequency d) (b : Bool) : V d :=
  ∫ t, mode k b t • z t

theorem inner_co (hz : Continuous z) (F : V d) (k : Frequency d) (b : Bool) :
    ⟪F, co z k b⟫_ℝ = ∫ t, mode k b t * ⟪F, z t⟫_ℝ := by
  rw [co, ← integral_inner (integrable_mode_smul k b hz)]
  simp_rw [tensor_inner_smul_right]

theorem hasSum_inner_sq (hz : Continuous z) (F : V d) :
    HasSum (fun k => ⟪F, co z k false⟫_ℝ ^ 2 + ⟪F, co z k true⟫_ℝ ^ 2)
      (∫ t, ⟪F, z t⟫_ℝ ^ 2) := by
  have hw : MemLp (fun t => ⟪F, z t⟫_ℝ) 2 volume :=
    (continuous_const.inner hz).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [inner_co hz]
  exact mode_parseval hw

theorem co_zero (hz : z ∈ modes K σ) (b : Bool) : co z 0 b = 0 := by
  cases b <;> simp [co, mode, UnitAddTorus.mFourier_zero, modes_integral hz]

theorem co_trace_sq (hz : z ∈ modes K σ) (k : Frequency d) (b : Bool) :
    (trace (co z k b)) ^ 2 ≤ traceFactor d σ * ⟪co z k b, co z k b⟫_ℝ := by
  by_cases hk : k = 0
  · simp [hk, co_zero hz, ← eye_inner]
  exact symbol_trace_sq (frequency_ne_zero K hk) (coefficient_symbol hk b hz)

theorem loads_sq (B : Loads d) (F : V d) :
    ⟪F,F⟫_ℝ = ⟪hydro d,F⟫_ℝ ^ 2 + ∑ i, ⟪B.dev i,F⟫_ℝ ^ 2 := by
  calc
    _ = ⟪⟪hydro d,F⟫_ℝ • hydro d + ∑ i, ⟪B.dev i,F⟫_ℝ • B.dev i, F⟫_ℝ :=
      congrArg (fun Y => ⟪Y,F⟫_ℝ) (B.complete F)
    _ = _ := by simp only [inner_add_left, sum_inner, tensor_inner_smul_left, sq]

theorem hasSum_norm_sq (B : Loads d) (hz : Continuous z) :
    HasSum (fun k => ⟪co z k false, co z k false⟫_ℝ + ⟪co z k true, co z k true⟫_ℝ)
      (∫ t, ⟪z t, z t⟫_ℝ) := by
  have hi (F : V d) : Integrable (fun t => ⟪F,z t⟫_ℝ ^ 2) volume :=
    ((continuous_const.inner hz).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs := (hasSum_inner_sq hz (hydro d)).add
    (hasSum_sum (s := Finset.univ) fun i _ => hasSum_inner_sq hz (B.dev i))
  simp_rw [loads_sq B]
  rw [integral_add (hi _) (integrable_finsetSum _ fun i _ => hi (B.dev i)),
    integral_finsetSum _ (fun i _ => hi (B.dev i))]
  apply hs.congr_fun
  intro k
  simp only [Finset.sum_add_distrib, add_add_add_comm]

theorem fluctuation_trace_le (B : Loads d) (hz : z ∈ modes K σ) :
    (∫ t, (trace (z t)) ^ 2) ≤ traceFactor d σ * (∫ t, ⟪z t,z t⟫_ℝ) := by
  have ht := hasSum_inner_sq (modes_continuous hz) (eye d)
  simp only [eye_inner] at ht
  have hm := (hasSum_norm_sq B (modes_continuous hz)).mul_left (traceFactor d σ)
  refine hasSum_le ?_ ht hm
  intro k
  rw [mul_add]
  exact add_le_add (co_trace_sq hz k false) (co_trace_sq hz k true)

end Milton.P14
