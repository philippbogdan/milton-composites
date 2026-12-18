import Milton.P8.Korn
import Milton.P8.WeightedMoments
import Milton.P8.Regression

/-!
A single frequency measure for the whole cell. Its total mass is the
variance of the extreme-phase indicator. The values at opposite
frequencies are retained in the same normalization as Parseval.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {p : Phase} {R : Tensor d}
variable {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ} {w : Field d}

def extremeIndicator (c : Cell d) : X d → ℝ := c.solidᶜ.indicator (fun _ => 1)

theorem extreme_lp (c : Cell d) : MemLp (extremeIndicator c) 2 c.avg :=
  MemLp.indicator c.measurable.compl (memLp_const 1)

theorem extreme_mean (c : Cell d) : (∫ x, extremeIndicator c x ∂c.avg) = 1 - c.frac := by
  rw [extremeIndicator, integral_indicator₀ (μ := c.avg) c.measurable.compl,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_compl₀ (μ := c.avg) c.measurable]
  simp [Cell.frac]

theorem extreme_sq (c : Cell d) (x : X d) : extremeIndicator c x ^ 2 = extremeIndicator c x := by
  by_cases hx : x ∈ c.solidᶜ
  · simp only [extremeIndicator, indicator_of_mem hx, one_pow]
  · simp only [extremeIndicator, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]

def extremeCoeff (c : Cell d) (u : X d → ℝ) : ℝ :=
  ∫ x, extremeIndicator c x * u x ∂c.avg

def frequencyMass (c : Cell d) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else
    extremeCoeff c (cw c.lattice k) ^ 2 + extremeCoeff c (sw c.lattice k) ^ 2

theorem frequencyMass_nonneg (c : Cell d) (k : Fin d → ℤ) : 0 ≤ frequencyMass c k := by
  unfold frequencyMass
  split
  · exact le_rfl
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem frequencyMass_sum (c : Cell d) : HasSum (frequencyMass c) (c.frac * (1-c.frac)) := by
  have hs := periodicParseval c.lattice (extreme_lp c)
  change HasSum (fun k => extremeCoeff c (cw c.lattice k) ^ 2 +
    extremeCoeff c (sw c.lattice k) ^ 2) (∫ x, extremeIndicator c x ^ 2 ∂c.avg) at hs
  simp only [extreme_sq, extreme_mean] at hs
  rw [show c.frac * (1-c.frac) = (1-c.frac) - (1-c.frac)^2 by ring]
  refine (hs.sub (hasSum_ite_eq (0 : Fin d → ℤ) ((1-c.frac)^2))).congr_fun ?_
  intro k
  by_cases hk : k = 0
  · subst k
    simp [frequencyMass, extremeCoeff, cw, sw, wave, extreme_mean]
  · simp only [frequencyMass, ite_eq_right hk, sub_zero]

theorem frequency_normals (hd : dimOK d) (L : Lattice d) (p : Phase) :
    ∃ n : (Fin d → ℤ) → X d, (∀ k, unitNormal (n k)) ∧
      ∀ k, k ≠ 0 → jump p (waveVector L k) = jump p (n k) := by
  have h (k : Fin d → ℤ) :
      ∃ n, unitNormal n ∧ (k ≠ 0 → jump p (waveVector L k) = jump p n) := by
    by_cases hk : k = 0
    · obtain ⟨n,hn⟩ := unitNormal_exists hd
      exact ⟨n,hn,fun he => (he hk).elim⟩
    · obtain ⟨n,hn,he⟩ := normalize_jump p (waveVector_ne L hk)
      exact ⟨n,hn,fun _ => he⟩
  choose n hn he using h
  exact ⟨n,hn,he⟩

theorem frequency_moment (hd : dimOK d) (p : Phase) (hR : pd R)
    (hf : 0 < c.frac) (hf' : c.frac < 1) :
    ∃ (n : (Fin d → ℤ) → X d) (M : Tensor d), M ∈ moments p R ∧
      (∀ k, k ≠ 0 → jump p (waveVector c.lattice k) = jump p (n k)) ∧
      ∀ U, HasSum (fun k => frequencyMass c k * (⟪U,U⟫_ℝ - quad (direction p R (n k)) U))
        (c.frac * (1-c.frac) * (⟪U,U⟫_ℝ - quad M U)) := by
  obtain ⟨n,hn,he⟩ := frequency_normals hd c.lattice p
  obtain ⟨M,hM,hs⟩ := weighted_moment hR p n hn (frequencyMass_nonneg c)
    (frequencyMass_sum c) (mul_pos hf (sub_pos.mpr hf'))
  exact ⟨n,M,hM,he,sum_direction_remainder n (frequencyMass_sum c) hs⟩

def modeVec (c : Cell d) (u : X d → ℝ) (w : Field d) : V d :=
  ∫ x, u x • w x ∂c.avg

theorem modeVec_coeff (h : WavePair c.lattice k u v a) (hw : MemLp w 2 c.avg)
    (i j : Fin d) : (modeVec c u w).val (i,j) = ∫ x, (w x).val (i,j) * u x ∂c.avg := by
  change coeff i j (∫ x, u x • w x ∂c.avg) = _
  rw [← (coeff i j).integral_comp_comm (wave_integrable h hw)]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm (u x) ((w x).val (i,j))

def modePower (c : Cell d) (u : X d → ℝ) (w : Field d) : ℝ :=
  ⟪modeVec c u w, modeVec c u w⟫_ℝ

theorem modePower_eq (h : WavePair c.lattice k u v a) (hw : MemLp w 2 c.avg) :
    modePower c u w = fullRead c u (fun x i j => (w x).val (i,j)) := by
  simp only [modePower, inner_eq_sum, modeVec_coeff h hw, fullRead, sq]

theorem tensor_parseval (hw : MemLp w 2 c.avg) :
    HasSum (fun k => modePower c (cw c.lattice k) w + modePower c (sw c.lattice k) w)
      (∫ x, ⟪w x,w x⟫_ℝ ∂c.avg) := by
  let G : X d → Array₂ d := fun x i j => (w x).val (i,j)
  have hg (i j : Fin d) : MemLp (fun x => G x i j) 2 c.avg := memLp_clm hw (coeff i j)
  have hi (i j : Fin d) : Integrable (fun x => (G x i j)^2) c.avg := (hg i j).integrable_sq
  have he : fullSquared c G = ∫ x, ⟪w x,w x⟫_ℝ ∂c.avg := by
    calc
      _ = ∫ x, ∑ i, ∑ j, (G x i j)^2 ∂c.avg := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
        exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hi i j)).symm)
      _ = _ := by simp only [G, inner_eq_sum, sq]
  rw [← he]
  refine (full_parseval hg).congr_fun fun k => ?_
  exact congrArg₂ (· + ·) (modePower_eq (cw_pair _ k) hw) (modePower_eq (sw_pair _ k) hw)

end Milton.P8
