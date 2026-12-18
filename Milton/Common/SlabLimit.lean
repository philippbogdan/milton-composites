import Milton.Common.Slab
import Mathlib.Tactic.FieldSimp

/-!
A fine periodic repetition decorrelates from a slab, even when its
position is chosen to repair the fraction. The proof compares translated
averages using shifts in the kernel of multiplication by the repetition
count. Their union becomes dense, and all translated averages have the
same limiting cost.
-/

noncomputable section
namespace Milton.Bounds

open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
attribute [local instance] circle_haar torus_haar

variable {d : ℕ} {k : Frequency d} {t : ℝ}

/-- A sequence of points of order dividing n tending to any prescribed
point of the circle. -/
theorem circle_grid (x : UnitAddCircle) :
    ∃ a : ℕ → UnitAddCircle, Tendsto a atTop (𝓝 x) ∧ ∀ n, n • a n = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : UnitAddCircle) = x := QuotientAddGroup.mk_surjective x
  let z (n : ℕ) := ⌊(n : ℝ) * r⌋
  let y (n : ℕ) := (z n : ℝ) / n
  have hy : Tendsto y atTop (𝓝 r) := by
    have hl : Tendsto (fun n : ℕ => r - 1/(n : ℝ)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
      (tendsto_const_nhds (x := r)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      change r - 1/(n:ℝ) ≤ (z n : ℝ)/n
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
      unfold z
      simpa only [mul_comm r] using (Int.lt_floor_add_one ((n:ℝ)*r)).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      exact (div_le_iff₀ hn').mpr (by rw [mul_comm]; exact Int.floor_le _)
  refine ⟨fun n => (y n : UnitAddCircle), ?_, ?_⟩
  · rw [← hr]
    exact ((AddCircle.continuous_mk' 1).tendsto r).comp hy
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨z n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, y]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem phase_grid (hk : k ≠ 0) (u : UnitAddCircle) :
    ∃ a : ℕ → T d, Tendsto (fun n => dotCircle k (a n)) atTop (𝓝 u) ∧
      ∀ n, n • a n = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  let v := DivisibleBy.div u (k i)
  obtain ⟨b, hb, hb0⟩ := circle_grid v
  let a (n : ℕ) : T d := Pi.single i (b n)
  have hd (n : ℕ) : dotCircle k (a n) = k i • b n := by
    unfold dotCircle a
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · exact fun j _ hji => by rw [Pi.single_eq_of_ne hji, smul_zero]
    · simp
  refine ⟨a, ?_, ?_⟩
  · simp_rw [hd]
    have he : k i • v = u := DivisibleBy.div_cancel u hi
    simpa only [he] using hb.const_smul (k i)
  · intro n
    ext j
    by_cases h : j = i
    · subst j; simp [a, hb0]
    · simp [a, h]

variable {g : T d → ℝ}

theorem repetition_integral {n : ℕ} (hn : n ≠ 0) (hg : Integrable g volume) :
    (∫ x : T d, g (n • x)) = ∫ x, g x := by
  have h := (mp_nsmul (d := d) hn)
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hg.1), h.map_eq]

theorem slabAverage_translate (k : Frequency d) (t : ℝ) {n : ℕ} {a : T d}
    (ha : n • a = 0) (g : T d → ℝ) (s : UnitAddCircle) :
    slabAverage k t (fun x => g (n • x)) (s + dotCircle k a) =
    slabAverage k t (fun x => g (n • x)) s := by
  unfold slabAverage
  rw [← integral_add_right_eq_self ((slab k t s).indicator (fun x => g (n • x))) a]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : dotCircle k (x+a) + s = dotCircle k x + (s + dotCircle k a) := by
    simp only [dotCircle, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  simp [indicator_apply, slab, he, smul_add, ha]

variable {N : ℕ → ℕ} {s : ℕ → UnitAddCircle} {s₀ : UnitAddCircle} {C : ℝ}

/-- Changing the shift to another shift with the same limit has vanishing
effect on uniformly bounded integrands. -/
theorem slabAverage_move (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {u : ℕ → UnitAddCircle} (hs : Tendsto s atTop (𝓝 s₀))
    (hu : Tendsto u atTop (𝓝 s₀))
    {G : ℕ → T d → ℝ} (hi : ∀ j, Integrable (G j) volume) (hb : ∀ j x, ‖G j x‖ ≤ C) :
    Tendsto (fun j => slabAverage k t (G j) (s j) - slabAverage k t (G j) (u j))
      atTop (𝓝 0) := by
  let P (j : ℕ) (x : T d) := (slab k t (s j)).indicator (G j) x -
    (slab k t (u j)).indicator (G j) x
  have h0 : Tendsto (fun j => ∫ x, P j x) atTop (𝓝 (∫ _x : T d, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C + C)
    · intro j
      exact ((hi j).indicator (measurableSet_slab k t (s j))).1.sub
        ((hi j).indicator (measurableSet_slab k t (u j))).1
    · exact integrable_const _
    · intro j
      filter_upwards with x
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_indicator_le_norm_self _ _).trans (hb j x))
        ((norm_indicator_le_norm_self _ _).trans (hb j x)))
    · filter_upwards [slab_stable hk ht s₀] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hs.eventually hx, hu.eventually hx] with j hj hj'
      simp only [P, indicator_apply, hj, hj', sub_self]
  simp only [integral_zero] at h0
  apply h0.congr'
  filter_upwards with j
  exact integral_sub ((hi j).indicator (measurableSet_slab k t (s j)))
    ((hi j).indicator (measurableSet_slab k t (u j)))

/-- Joint limit of the microscopic period and the slab shift. -/
theorem tendsto_slabAverage (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g volume) (hb : ∀ x, ‖g x‖ ≤ C)
    (hn : ∀ j, N j ≠ 0) (hN : Tendsto N atTop atTop)
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun j => slabAverage k t (fun x => g (N j • x)) (s j))
      atTop (𝓝 (t * ∫ x, g x)) := by
  let G (j : ℕ) (x : T d) := g (N j • x)
  let I (j : ℕ) := slabAverage k t (G j)
  have hg' (j : ℕ) : Integrable (G j) volume :=
    (mp_nsmul (hn j)).integrable_comp_of_integrable hg
  have hb' (j : ℕ) (x : T d) : ‖G j x‖ ≤ C := hb _
  have hi (j : ℕ) : Continuous (I j) := continuous_slabAverage hk ht (hg' j)
  have hbI (j : ℕ) (r : UnitAddCircle) : ‖I j r‖ ≤ C := by
    have hm (x : T d) : ‖(slab k t r).indicator (G j) x‖ ≤ C :=
      (norm_indicator_le_norm_self _ _).trans (hb' j x)
    simpa [I, slabAverage] using norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall hm)
  have he (r : UnitAddCircle) :
      Tendsto (fun j => I j (s j) - I j r) atTop (𝓝 0) := by
    obtain ⟨a, ha, ha0⟩ := phase_grid hk (r - s₀)
    let u (j : ℕ) := s j + dotCircle k (a (N j))
    have hu : Tendsto u atTop (𝓝 r) := by
      have h := hs.add (ha.comp hN)
      rw [add_sub_cancel] at h
      exact h
    apply (slabAverage_move hk ht hu (tendsto_const_nhds (x := r)) hg' hb').congr'
    filter_upwards with j
    exact congrArg (· - I j r) (slabAverage_translate k t (ha0 (N j)) g (s j))
  have h0 : Tendsto (fun j => ∫ r, I j (s j) - I j r) atTop
      (𝓝 (∫ _r : UnitAddCircle, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C + C)
    · intro j
      exact (continuous_const.sub (hi j)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards with r
      exact (norm_sub_le _ _).trans (add_le_add (hbI j _) (hbI j _))
    · exact Eventually.of_forall he
  simp only [integral_zero] at h0
  rw [← tendsto_sub_nhds_zero_iff]
  apply h0.congr'
  filter_upwards with j
  have hi' : Integrable (I j) volume :=
    (hi j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const _) hi']
  have hmean : ∫ r, I j r = t * ∫ x, g x := by
    rw [mean_slabAverage k ht (hg' j), repetition_integral (hn j) hg]
  rw [hmean]
  simp [I, G]

end Milton.Bounds
