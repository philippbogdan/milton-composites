import Milton.P7.Bridge
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A common weak limit and localization

All second differences use a single ultrafilter refining the positive
integer limit. Riesz representation turns the scalar limits into L²
fields. Dominated convergence on a measurable subset identifies their
values wherever the approximants have locally stabilized.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- An ultrafilter fixes the same limiting procedure for all fields. -/
theorem weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F : Ultrafilter ℕ) {u : ℕ → E} {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) :
    ∃ U : E, ∀ g, Tendsto (fun n => ⟪g, u n⟫_ℂ) (F : Filter ℕ) (𝓝 ⟪g, U⟫_ℂ) := by
  have hlim : ∀ g : E, ∃ z : ℂ, ‖z‖ ≤ B * ‖g‖ ∧
      Tendsto (fun n => ⟪u n, g⟫_ℂ) (F : Filter ℕ) (𝓝 z) := by
    intro g
    have he : ∀ n, ‖⟪u n, g⟫_ℂ‖ ≤ B * ‖g‖ := fun n =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) (B * ‖g‖)).ultrafilter_le_nhds
      (F.map (fun n => ⟪u n, g⟫_ℂ)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact mem_of_superset (univ_mem : Set.univ ∈ (F : Filter ℕ)) (by
          intro n _
          simpa [Metric.mem_closedBall] using he n))
    exact ⟨z, by simpa [Metric.mem_closedBall] using hz, by rwa [Ultrafilter.coe_map] at ht⟩
  choose L hB hL using hlim
  let φ : E →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := by
        intro x y
        apply tendsto_nhds_unique_of_eventuallyEq (hL (x+y)) ((hL x).add (hL y))
        exact Eventually.of_forall fun n => inner_add_right _ _ _
      map_smul' := by
        intro c x
        change L (c • x) = c * L x
        apply tendsto_nhds_unique_of_eventuallyEq (hL (c • x))
          ((tendsto_const_nhds (x := c)).mul (hL x))
        exact Eventually.of_forall fun n => inner_smul_right _ _ _ }
  let U := (InnerProductSpace.toDual ℂ E).symm (φ.mkContinuous B hB)
  refine ⟨U, fun g => ?_⟩
  have ht : Tendsto (fun n => ⟪u n, g⟫_ℂ) (F : Filter ℕ) (𝓝 ⟪U, g⟫_ℂ) := by
    rw [show ⟪U, g⟫_ℂ = L g from InnerProductSpace.toDual_symm_apply]
    exact hL g
  simpa only [Complex.star_def, inner_conj_symm] using ht.star

def WeakSeries (F : Filter ℕ) (u : ℕ → T → ℂ) (U : H) : Prop :=
  ∀ g : H, Tendsto (fun n => ∫ x : T, u n x * star (g x)) F (𝓝 ⟪g, U⟫_ℂ)

theorem bounded_weak (F : Ultrafilter ℕ) {u : ℕ → T → ℂ} {B : ℝ}
    (hc : ∀ n, Continuous (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B) :
    ∃ U : H, WeakSeries (F : Filter ℕ) u U := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 0)
  have hm : ∀ n, MemLp (u n) 2 (volume : Measure T) :=
    fun n => MemLp.of_bound (hc n).aestronglyMeasurable B (ae_of_all _ (hb n))
  let y : ℕ → H := fun n => (hm n).toLp (u n)
  have hnorm : ∀ n, ‖y n‖ ≤ B := by
    intro n
    have he : ∀ᵐ x, ‖(y n) x‖ ≤ B := by
      filter_upwards [(hm n).coeFn_toLp] with x hx
      exact (congrArg norm hx).le.trans (hb n x)
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB he
  obtain ⟨U, hU⟩ := weak_limit F hnorm
  refine ⟨U, fun g => ?_⟩
  apply (hU g).congr'
  filter_upwards with n
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hm n).coeFn_toLp] with x hx
  rw [RCLike.inner_apply]
  change (y n) x = u n x at hx
  rw [hx]
  rfl

theorem WeakSeries.add {F : Filter ℕ} {u v : ℕ → T → ℂ} {U V : H}
    (hu : WeakSeries F u U) (hv : WeakSeries F v V)
    (hc : ∀ n, Continuous (u n)) (hd : ∀ n, Continuous (v n)) :
    WeakSeries F (fun n x => u n x + v n x) (U + V) := by
  intro g
  have hi : ∀ w : T → ℂ, Continuous w → Integrable (fun x : T => w x * star (g x)) := by
    intro w hw
    have hm : MemLp w 2 (volume : Measure T) :=
      hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply (L2.integrable_inner (𝕜 := ℂ) g (hm.toLp w)).congr
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, hx]
    rfl
  rw [inner_add_right]
  apply ((hu g).add (hv g)).congr'
  filter_upwards with n
  simp only [add_mul, integral_add (hi (u n) (hc n)) (hi (v n) (hd n))]

private def cut (g : H) {s : Set T} (hs : MeasurableSet s) : H :=
  ((Lp.memLp g).indicator hs.nullMeasurableSet).toLp _

private theorem cut_ae (g : H) {s : Set T} (hs : MeasurableSet s) :
    ⇑(cut g hs) =ᵐ[volume] s.indicator (fun x => g x) :=
  ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp

theorem WeakSeries.locate {F : Filter ℕ} [F.NeBot] {u : ℕ → T → ℂ} {U : H} {B : ℝ}
    {s : Set T} {d : T → ℂ} (hu : WeakSeries F u U) (hF : F ≤ atTop)
    (hc : ∀ n, Continuous (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hd : Measurable d) (hs : MeasurableSet s)
    (he : ∀ᵐ x : T, x ∈ s → ∀ᶠ n in atTop, u n x = d x) :
    ∀ᵐ x : T, x ∈ s → U x = d x := by
  have hm : MemLp (s.indicator d) 2 (volume : Measure T) := by
    apply MemLp.of_bound (hd.indicator hs).aestronglyMeasurable B
    filter_upwards [he] with x hx
    by_cases h : x ∈ s
    · obtain ⟨n, hn⟩ := (hx h).exists
      rw [Set.indicator_of_mem h, ← hn]
      exact hb n x
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact (norm_nonneg _).trans (hb 0 x)
  let D := hm.toLp _
  have hid : cut U hs = D := by
    apply ext_inner_left ℂ
    intro g
    have eq : ⟪g, cut U hs⟫_ℂ = ⟪cut g hs, U⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [cut_ae U hs, cut_ae g hs] with x h₁ h₂
      rw [h₁, h₂]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [eq]
    apply tendsto_nhds_unique (hu (cut g hs))
    apply Tendsto.mono_left _ hF
    rw [L2.inner_def]
    apply tendsto_integral_of_dominated_convergence (fun x : T => B * ‖cut g hs x‖)
    · intro n
      exact (hc n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (cut g hs)).star
    · exact ((Lp.memLp (cut g hs)).integrable (by norm_num)).norm.const_mul B
    · intro n
      filter_upwards with x
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
    · filter_upwards [he, hm.coeFn_toLp, cut_ae g hs] with x hx hD hg
      apply EventuallyEq.tendsto
      change D x = s.indicator d x at hD
      by_cases h : x ∈ s
      · filter_upwards [hx h] with n hn
        rw [RCLike.inner_apply, hD, hg, hn, Set.indicator_of_mem h, Set.indicator_of_mem h]
        rfl
      · filter_upwards with n
        simp [hD, hg, h]
  filter_upwards [cut_ae U hs, hm.coeFn_toLp] with x hx hD
  intro h
  change D x = s.indicator d x at hD
  rw [hid, hD, Set.indicator_of_mem h, Set.indicator_of_mem h] at hx
  exact hx.symm

end Milton.P7
