import Milton.P6.Direction
import Mathlib.Tactic.Linarith

/-!
In any measurable parent region the volume occupied by stripes is a
continuous function of their width. We may tune that width to give
the exact prescribed share, for each chosen finite frequency.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Set
open scoped Topology Classical

def band (r : ℝ) : Set UnitAddCircle := Metric.closedBall 0 (r/2)

theorem measurable_band (r : ℝ) : MeasurableSet (band r) :=
  Metric.isClosed_closedBall.measurableSet

theorem volume_band {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    volume.real (band r) = r := by
  have h := AddCircle.volume_closedBall 1 (x := 0) (r/2)
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    show 2 * (r/2) = r by ring, min_eq_right hr.2] at h
  rw [measureReal_def]
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal hr.1)

def stripe (d : Fin 3 → ℤ) (n : ℕ) (r : ℝ) := fast d n ⁻¹' band r

def slice (d : Fin 3 → ℤ) (n : ℕ) (S : Set T) (r : ℝ) : Set T := S ∩ stripe d n r

variable {d : Fin 3 → ℤ} {S : Set T} {a b : ℝ}

theorem measurable_stripe (d : Fin 3 → ℤ) (n : ℕ) (r : ℝ) : MeasurableSet (stripe d n r) :=
  (measurable_band r).preimage (fast_continuous d n).measurable

theorem measurable_slice (hS : MeasurableSet S) (d : Fin 3 → ℤ) (n : ℕ) (r : ℝ) :
    MeasurableSet (slice d n S r) := hS.inter (measurable_stripe d n r)

theorem volume_stripe (hd : d ≠ 0) (n : ℕ) (ha : a ∈ Icc (0:ℝ) 1) :
    volume.real (stripe d n a) = a :=
  ((fast_preserving hd n).measureReal_preimage (measurable_band a).nullMeasurableSet).trans
    (volume_band ha)

theorem stripe_mono (d : Fin 3 → ℤ) (n : ℕ) (hab : a ≤ b) :
    stripe d n a ⊆ stripe d n b :=
  preimage_mono (Metric.closedBall_subset_closedBall (by linarith))

theorem slice_mono (d : Fin 3 → ℤ) (n : ℕ) (S : Set T) (hab : a ≤ b) :
    slice d n S a ⊆ slice d n S b := inter_subset_inter_right _ (stripe_mono d n hab)

private theorem slice_diff (hd : d ≠ 0) (n : ℕ) (hS : MeasurableSet S)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    volume.real (slice d n S b) - volume.real (slice d n S a) ≤ b-a := by
  calc
    _ = volume.real (slice d n S b \ slice d n S a) :=
      (measureReal_sdiff (slice_mono _ _ _ hab) (measurable_slice hS d n a)).symm
    _ ≤ volume.real (stripe d n b \ stripe d n a) := by
      refine measureReal_mono ?_
      exact fun x hx => ⟨hx.1.2, fun h => hx.2 ⟨hx.1.1, h⟩⟩
    _ = _ := by rw [measureReal_sdiff (stripe_mono d n hab) (measurable_stripe d n a),
      volume_stripe hd n hb, volume_stripe hd n ha]

theorem slice_continuous (hd : d ≠ 0) (n : ℕ) (hS : MeasurableSet S) :
    ContinuousOn (fun r => volume.real (slice d n S r)) (Icc (0:ℝ) 1) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have haux {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
      |volume.real (slice d n S b) - volume.real (slice d n S a)| ≤ |b-a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (slice_mono d n S hab))),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact slice_diff hd n hS ha hb hab
  rcases le_total y x with h | h
  · exact haux hy hx h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact haux hx hy h

theorem exact_width (hd : d ≠ 0) (n : ℕ) (hS : MeasurableSet S)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∃ r ∈ Icc (0:ℝ) 1, volume.real (slice d n S r) = θ * volume.real S := by
  refine intermediate_value_Icc zero_le_one (slice_continuous hd n hS) ?_
  constructor
  · refine (measureReal_mono (show slice d n S 0 ⊆ stripe d n 0 from inter_subset_right)).trans ?_
    rw [volume_stripe hd n (left_mem_Icc.mpr zero_le_one)]
    exact mul_nonneg hθ.1 measureReal_nonneg
  · refine (mul_le_of_le_one_left measureReal_nonneg hθ.2).trans ?_
    have h : volume.real (S \ slice d n S 1) ≤ volume.real (univ \ stripe d n 1) := by
      refine measureReal_mono ?_
      exact fun x hx => ⟨mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
    rw [measureReal_sdiff (show slice d n S 1 ⊆ S from inter_subset_left) (measurable_slice hS d n 1),
      measureReal_sdiff (subset_univ _) (measurable_stripe d n 1),
      volume_stripe hd n (right_mem_Icc.mpr zero_le_one),
      show volume.real (univ : Set T) = 1 by simp [measureReal_def]] at h
    exact sub_nonpos.mp (by simpa only [sub_self] using h)

end Milton.P6
