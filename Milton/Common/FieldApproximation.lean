import Milton.Common.ConvolveFields

/-!
# Simultaneous smooth approximation

A single scalar sequence regularizes any finite list of field tests.
Every test preserves its mean. On a prescribed compact subset of the
open extreme phase the formerly supported fields still vanish, exactly,
for all sufficiently large indices.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {k : ℕ → X d → ℝ} {c : Cell d}
  {H : V d} {z : Field d}

structure Smoothing (L : Lattice d) (k : ℕ → X d → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (k n)
  per : ∀ n, periodic L (k n)
  mass : ∀ n x, (∫ y, k n (x-y) ∂periodMeasure L) = 1
  mean : ∀ f : X d → ℝ, MemLp f 2 (periodMeasure L) → periodic L f →
    ∀ n, (∫ x, conv L (k n) f x ∂periodMeasure L) = ∫ x, f x ∂periodMeasure L
  approx : ∀ f : X d → ℝ, MemLp f 2 (periodMeasure L) → periodic L f →
    Tendsto (fun n => ∫ x, (conv L (k n) f x - f x)^2 ∂periodMeasure L) atTop (𝓝 0)
  zero : ∀ f : X d → ℝ, MemLp f 2 (periodMeasure L) → periodic L f →
    ∀ K U : Set (X d), IsCompact K → IsOpen U → K ⊆ U →
      periodic L (fun x => x ∈ U) →
      (∀ᵐ x ∂periodMeasure L, x ∈ U → f x = 0) →
      ∀ᶠ n in atTop, ∀ x ∈ K, conv L (k n) f x = 0

namespace Smoothing

variable (h : Smoothing c.lattice k)
include h

theorem field_mean (hz : atMean c H z) (n : ℕ) :
    (∫ x, convField c.lattice (k n) z x ∂c.avg) = H :=
  convField_mean (h.smooth n) hz (fun f hf hp => h.mean f hf hp n)

theorem field_per (z : Field d) (n : ℕ) :
    periodic c.lattice (convField c.lattice (k n) z) :=
  convField_periodic (h.per n) z

theorem field_smooth (hz : atMean c H z) (n : ℕ) :
    ContDiff ℝ ∞ (convField c.lattice (k n) z) :=
  convField_smooth (h.smooth n) hz.2.1

theorem field_div (hz : stress c H z) (n : ℕ) (x : X d) (i : Fin d) :
    ∑ j, partialX j (entryFn (convField c.lattice (k n) z) i j) x = 0 :=
  convField_div hz (h.smooth n) (h.per n) x i

theorem field_strain (hz : strain c H z) (n : ℕ) :
    ∃ v : X d → X d, ContDiff ℝ ∞ v ∧ periodic c.lattice v ∧
      ∀ x, convField c.lattice (k n) z x = H + sym (jac v x) :=
  convField_strain hz (h.smooth n) (h.per n) (h.mass n)

theorem field_approx (hz : atMean c H z) :
    Tendsto (fun n => ∫ x, ‖convField c.lattice (k n) z x - z x‖^2 ∂c.avg)
      atTop (𝓝 0) := by
  let E (n : ℕ) (i j : Fin d) (x : X d) :=
    entryFn (convField c.lattice (k n) z) i j x - entryFn z i j x
  have hi (n : ℕ) (i j : Fin d) : Integrable (fun x => E n i j x ^ 2) c.avg := by
    have h₁ := memLp_period_continuous c.lattice (h.field_smooth hz n).continuous
    exact ((memLp_entryFn h₁ i j).sub (memLp_entryFn hz.2.1 i j)).integrable_sq
  have he (n : ℕ) : (∫ x, ‖convField c.lattice (k n) z x - z x‖^2 ∂c.avg) =
      ∑ i, ∑ j, ∫ x, E n i j x ^ 2 ∂c.avg := by
    simp only [norm_sq_eq_entries]
    change (∫ x, ∑ i, ∑ j, E n i j x ^ 2 ∂c.avg) = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi n i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi n i j)
  have ht (i j : Fin d) :
      Tendsto (fun n => ∫ x, E n i j x ^ 2 ∂c.avg) atTop (𝓝 0) := by
    simp only [E, convField_entry]
    exact h.approx _ (memLp_entryFn hz.2.1 i j) (fun r x => congrArg (coeff i j) (hz.1 r x))
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ fun j _ => ht i j)

theorem field_zero (hz : atMean c H z) {K U : Set (X d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hp : periodic c.lattice (fun x => x ∈ U))
    (hv : ∀ᵐ x ∂c.avg, x ∈ U → z x = 0) :
    ∀ᶠ n in atTop, ∀ x ∈ K, convField c.lattice (k n) z x = 0 := by
  have he (i j : Fin d) :
      ∀ᶠ n in atTop, ∀ x ∈ K, conv c.lattice (k n) (entryFn z i j) x = 0 := by
    refine h.zero _ (memLp_entryFn hz.2.1 i j)
      (fun r x => congrArg (coeff i j) (hz.1 r x)) K U hK hU hKU hp ?_
    filter_upwards [hv] with x hx hxu
    exact (congrArg (coeff i j) (hx hxu)).trans (map_zero _)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => he i j] with n hn x hx
  ext ⟨i,j⟩
  change entryFn (convField c.lattice (k n) z) i j x = 0
  rw [convField_entry, hn i j x hx]

theorem smooth_stress (hy : stress c H z) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Field d, ContDiff ℝ ∞ y ∧ periodic c.lattice y ∧
      (∫ x, y x ∂c.avg) = H ∧
      (∀ x i, ∑ j, partialX j (fun x => (y x).val (i,j)) x = 0) ∧
      (∫ x, ‖y x - z x‖ ^ 2 ∂c.avg) ≤ ε := by
  obtain ⟨n,hn⟩ := ((h.field_approx hy.1).eventually (gt_mem_nhds hε)).exists
  exact ⟨_,h.field_smooth hy.1 n,h.field_per z n,h.field_mean hy.1 n,h.field_div hy n,hn.le⟩

end Smoothing
end Milton.Elastic
