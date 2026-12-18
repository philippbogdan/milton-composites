import Milton.P6.Cuts
import Mathlib.Tactic.Positivity

/-!
Choose all geometry before the loads. The parent region may already
depend on the approximation index. At each index the threshold for the
next frequency may depend on all the earlier choices.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Filter Set
open scoped Topology Classical InnerProductSpace

/-- On a fixed parent of positive mass any sequence of exact widths
converges to the stated layer share. -/
theorem width_limit {d : Fin 3 → ℤ} (hd : d ≠ 0) {S : Set T} (hS : MeasurableSet S)
    (hp : 0 < volume.real S) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    {r : ℕ → ℝ} (hr : ∀ n, volume.real (slice d n S (r n)) = θ * volume.real S) :
    Tendsto r atTop (𝓝 θ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε / 2) (min θ (1 - θ))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hθ.1 (sub_pos.mpr hθ.2))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have ha : θ - δ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)), by linarith [hθ.2]⟩
  have hb : θ + δ ∈ Icc (0:ℝ) 1 := by
    have h : δ ≤ 1 - θ := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [hθ.1]
  have hl := (slice_volume_tendsto hd hS ha).eventually
    (gt_mem_nhds (mul_pos hδ hp))
  have hu := (slice_volume_tendsto hd hS hb).eventually
    (lt_mem_nhds (neg_neg_of_pos (mul_pos hδ hp)))
  filter_upwards [hl, hu] with n h₁ h₂
  have hmin : θ - δ < r n := by
    by_contra! h
    have hm := measureReal_mono (μ := (volume : Measure T)) (slice_mono d n S h)
    rw [hr] at hm
    linarith
  have hmax : r n < θ + δ := by
    by_contra! h
    have hm := measureReal_mono (μ := (volume : Measure T)) (slice_mono d n S h)
    rw [hr] at hm
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

def coord (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

theorem coord_ne_zero (i : Fin 3) : coord i ≠ 0 := by
  intro h
  simpa [coord] using congrFun h i

theorem polar_coord (i : Fin 3) (w : H) : polar (coord i) w = axis i w := by
  apply PiLp.ext
  intro j
  by_cases hj : j = i <;> simp [coord, hj]

theorem skew_coord (i j : Fin 3) (hj : j ≠ i) (w : H) : skew i j (coord i) w = axis j w := by
  simp [skew_apply, coord, hj]

/-- An axis split, simultaneously small in all three projected tests. -/
theorem fine_layers (i : Fin 3) (S : Set T) (hS : MeasurableSet S) (hp : 0 < volume.real S)
    (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ n ≥ M, ∃ r ∈ Icc (0:ℝ) 1, dist r θ < ε ∧
      volume.real (slice (coord i) n S r) = θ * volume.real S ∧
      (let w := mask (slice (coord i) n S r) - (θ:ℂ) • mask S
       ‖Gᗮ.starProjection (axis i w)‖ < ε ∧
        ∀ j, j ≠ i → ‖G.starProjection (axis j w)‖ < ε) := by
  have hd := coord_ne_zero i
  have hc : θ ∈ Icc (0:ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  choose r hr hv using fun n => exact_width hd n hS hc
  let w (n : ℕ) := mask (slice (coord i) n S (r n)) - (θ:ℂ) • mask S
  have good (R : WaveTest) (hR : ∀ k, R k (mode k) = 0) :
      ∀ᶠ n in atTop, ‖R (coord i) (w n)‖ < ε := by
    simpa only [w, dist_zero_right] using
      Metric.tendsto_nhds.mp (adjusted_oscillation R hR hd hS hc r hv) ε hε
  have hall : ∀ᶠ n in atTop, ∀ j, ‖skewTest i j (coord i) (w n)‖ < ε :=
    eventually_all.mpr fun j => good (skewTest i j) (skewTest_mode i j)
  have hwidth := Metric.tendsto_nhds.mp (width_limit hd hS hp hθ hv) ε hε
  obtain ⟨n, hn, hw, hnrm, ht⟩ :=
    ((eventually_ge_atTop M).and (hwidth.and ((good polarTest polarTest_mode).and hall))).exists
  refine ⟨n, hn, r n, hr n, hw, hv n, ?_, ?_⟩
  · rw [← polar_coord]
    exact hnrm
  · intro j hj
    rw [← skew_coord i j hj]
    exact ht j

abbrev Regions := ℕ → Set T
def rest (S A : Regions) : Regions := fun n => S n \ A n
def bands (i : Fin 3) (S : Regions) (N : ℕ → ℕ) (r : ℕ → ℝ) : Regions :=
  fun n => slice (coord i) (N n) (S n) (r n)

def increment (θ : ℝ) (S A : Regions) (n : ℕ) : H := mask (A n) - (θ : ℂ) • mask (S n)

structure Split (i : Fin 3) (θ : ℝ) (S A : Regions) : Prop where
  parent : ∀ n, MeasurableSet (S n)
  meas : ∀ n, MeasurableSet (A n)
  part : ∀ n, A n ⊆ S n
  mass : ∀ n, volume.real (A n) = θ * volume.real (S n)
  normal : Tendsto (fun n => Gᗮ.starProjection (axis i (increment θ S A n))) atTop (𝓝 0)
  tangent : ∀ j, j ≠ i →
    Tendsto (fun n => G.starProjection (axis j (increment θ S A n))) atTop (𝓝 0)

variable {i : Fin 3} {θ : ℝ} {S A : Regions}

theorem Split.meas_rest (h : Split i θ S A) (n : ℕ) : MeasurableSet (rest S A n) :=
  (h.parent n).diff (h.meas n)

theorem Split.mass_rest (h : Split i θ S A) (n : ℕ) :
    volume.real (rest S A n) = (1-θ) * volume.real (S n) := by
  rw [rest, measureReal_sdiff (h.part n) (h.meas n), h.mass]
  ring

/-- Widths converge to θ. The chosen frequency N n + 1 can exceed
any prescribed sequence of lower bounds M, including bounds that depend
on the periods already chosen on the path to the parent. -/
theorem split_exists (i : Fin 3) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (S : Regions) (hS : ∀ n, MeasurableSet (S n)) (hp : ∀ n, 0 < volume.real (S n))
    (M : ℕ → ℕ) :
    ∃ N r, (∀ n, M n ≤ N n) ∧ (∀ n, r n ∈ Icc (0:ℝ) 1) ∧ Tendsto r atTop (𝓝 θ) ∧
      Split i θ S (bands i S N r) := by
  let ε (n : ℕ) := 1 / (n + 1 : ℝ)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (n : ℝ)) 1).mpr tendsto_natCast_atTop_atTop
    exact htop.const_div_atTop 1
  choose N hN r hr hw hv hh using fun n =>
    fine_layers i (S n) (hS n) (hp n) θ hθ (ε n) (by unfold ε; positivity) (M n)
  refine ⟨N, r, hN, hr, ?_, hS, fun n => measurable_slice (hS n) _ _ _,
    fun _ => inter_subset_left, hv, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (dist_eq_norm (r n) θ ▸ (hw n).le)) hε
  · exact squeeze_zero_norm (fun n => (hh n).1.le) hε
  · exact fun j hj => squeeze_zero_norm (fun n => ((hh n).2 j hj).le) hε

end Milton.P6
