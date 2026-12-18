import Milton.Common.Periodic.Effective
import Milton.Common.Signed

/-!
Cube trials for the mixed support. First fix a single actual layout W.
A closest trial is unnecessary. Choose one approximate minimizer for
each load on W, then take their weighted sum. The comparison with all
periods uses density of the cube responses as *pairs*.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {A : Family d} {h : ℝ}
variable {W : Density d} {B : Loads d} {p : Pair d} {K : Lattice d}
variable {ε η : Sign} {r : ℝ} {z : Wave d} {y : Fin (q d) → Wave d}

theorem continuous_reading (B : Loads d) (ε η : Sign) (r : ℝ) :
    Continuous (reading B ε η r) :=
  (continuous_const.mul (continuous_bulkRead ε)).add (continuous_shearRead B η)

theorem Good.integrable_mixed (hw : Good W h) (r : ℝ) (hz : trial K ε (hydro d) z)
    (hy : ∀ i, trial K η (B.dev i) (y i)) :
    Integrable (mixed W ε η r z y) volume :=
  ((hw.integrable ε hz.memLp).const_mul r).add
    ((integrable_finsetSum _ fun i _ => hw.integrable η (hy i).memLp).div_const _)

theorem Good.integral_mixed (hw : Good W h) (r : ℝ) (hz : trial K ε (hydro d) z)
    (hy : ∀ i, trial K η (B.dev i) (y i)) :
    (∫ x, mixed W ε η r z y x) = r * (∫ x, W ε x (z x)) +
      (∑ i, ∫ x, W η x (y i x)) / (q d : ℝ) := by
  have hi i := hw.integrable η (hy i).memLp
  unfold mixed
  rw [integral_add ((hw.integrable ε hz.memLp).const_mul r)
    ((integrable_finsetSum _ fun i _ => hi i).div_const _), integral_const_mul,
    integral_div, integral_finsetSum _ (fun i _ => hi i)]

theorem effective.near_trial (he : effective K W p) (σ : Sign)
    (F : V d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z, trial K σ F z ∧ (∫ x, W σ x (z x)) ≤ quad (pick p σ) F + δ := by
  by_contra! h
  have hl : quad (pick p σ) F + δ ≤ quad (pick p σ) F := by
    apply (he.2 σ F).2
    rintro _ ⟨z,hz,_,rfl⟩
    exact (h z hz).le
  linarith

theorem effective.reading_le (he : effective K W p) (hw : Good W h)
    (hr : 0 ≤ r) (hz : trial K ε (hydro d) z) (hy : ∀ i, trial K η (B.dev i) (y i)) :
    reading B ε η r p ≤ ∫ x, mixed W ε η r z y x := by
  rw [hw.integral_mixed r hz hy]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hr)
    (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg (q d)))
  · exact (he.2 ε (hydro d)).1 ⟨z,hz,hw.integrable ε hz.memLp,rfl⟩
  · intro i _
    exact (he.2 η (B.dev i)).1 ⟨y i,hy i,hw.integrable η (hy i).memLp,rfl⟩

private theorem average_sum_bound {n : ℕ} {u v : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ i, u i ≤ v i + δ) :
    (∑ i, u i) / (n : ℝ) ≤ (∑ i, v i) / (n : ℝ) + δ := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  by_cases hn : n = 0
  · simp [hn, hδ.le]
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)).trans_eq ?_
    rw [add_div, mul_div_cancel_left₀ _ hn']

theorem effective.reading_approx (he : effective K W p) (hw : Good W h)
    (B : Loads d) (ε η : Sign) (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z y, trial K ε (hydro d) z ∧ (∀ i, trial K η (B.dev i) (y i)) ∧
      (∫ x, mixed W ε η r z y x) ≤ reading B ε η r p + (r+1)*δ := by
  obtain ⟨z,hz,hz'⟩ := he.near_trial ε (hydro d) hδ
  choose y hy hy' using fun i => he.near_trial η (B.dev i) hδ
  refine ⟨z,y,hz,hy,?_⟩
  rw [hw.integral_mixed r hz hy]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz' hr) (average_sum_bound hδ hy')).trans_eq ?_
  unfold reading
  ring

/-- Equality of all lower bounds, including the case r = 0. The proof
takes the tuple of all trials only after choosing one common layout. -/
theorem lowerBounds_costs_of_cube (hw : ∀ W, A W → Good W h)
    (hcube : pairs A = closure {p | ∃ W, A W ∧ effective (cube d) W p})
    (B : Loads d) (ε η : Sign) (r : ℝ) (hr : 0 ≤ r) :
    lowerBounds (costs A B ε η r) =
      lowerBounds (reading B ε η r '' pairs A) := by
  ext v
  constructor
  · intro hv
    rintro _ ⟨p,hp,rfl⟩
    rw [hcube] at hp
    refine closure_minimal ?_ (isClosed_le (continuous_const (y := v))
      (continuous_reading B ε η r)) hp
    rintro p ⟨W,hA,he⟩
    change v ≤ reading B ε η r p
    by_contra! hlt
    let δ := (v - reading B ε η r p) / (2*(r+1))
    have ht : 0 < 2*(r+1) := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) ht
    obtain ⟨z,y,hz,hy,hbound⟩ := he.reading_approx (hw W hA) B ε η hr hδ
    have hle : v ≤ ∫ x, mixed W ε η r z y x :=
      hv ⟨W,z,y,hA,hz,hy,(hw W hA).integrable_mixed r hz hy,rfl⟩
    have hδ' : δ * (2*(r+1)) = v - reading B ε η r p := div_mul_cancel₀ _ ht.ne'
    linarith
  · intro hv
    rintro _ ⟨W,z,y,hA,hz,hy,_,rfl⟩
    obtain ⟨p,he⟩ := (hw W hA).effective (cube d)
    have hp : p ∈ pairs A := subset_closure ⟨_,W,hA,he⟩
    exact (hv (mem_image_of_mem _ hp)).trans (he.reading_le (hw W hA) hr hz hy)

end Milton.Bounds
