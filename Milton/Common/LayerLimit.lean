import Milton.Common.LayerCells
import Milton.Common.SlabLimit
import Mathlib.Tactic.Ring

/-!
A single frequency and a single slab shift specify the physical layout.
The fields prepared here are the unprojected comparison fields.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set Filter
open scoped Topology Classical

variable {d : ℕ} {k : Frequency d} {t : ℝ}
variable {N : ℕ → ℕ} {s : ℕ → UnitAddCircle} {s₀ : UnitAddCircle}

def tile (W : Density d) (n : ℕ) : Density d := fun σ x => W σ (n • x)

def layer (W Z : Density d) (k : Frequency d) (t : ℝ) (s : UnitAddCircle) (n : ℕ) :
    Density d := splice (tile W n) (tile Z n) (slab k t s)

/-- Use the same geometry to join tensor fields, local costs, or any
other data. -/
def pasted {E : Type*} (u v : T d → E) (k : Frequency d) (t : ℝ)
    (s : UnitAddCircle) (n : ℕ) (x : T d) : E :=
  if x ∈ slab k t s then u (n • x) else v (n • x)

theorem layer_cost (W Z : Density d) (k : Frequency d) (t : ℝ)
    (s : UnitAddCircle) (n : ℕ) (σ : Sign) (u v : Wave d) :
    (fun x => layer W Z k t s n σ x (pasted u v k t s n x)) =
    pasted (fun x => W σ x (u x)) (fun x => Z σ x (v x)) k t s n := by
  funext x
  by_cases h : x ∈ slab k t s <;> simp [pasted, layer, splice, tile, h]

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_pasted {u v : T d → E} (hu : Integrable u volume)
    (hv : Integrable v volume) (k : Frequency d) (t : ℝ) (s : UnitAddCircle)
    {n : ℕ} (hn : n ≠ 0) : Integrable (pasted u v k t s n) volume :=
  Integrable.piecewise (measurableSet_slab k t s).nullMeasurableSet
    ((mp_nsmul hn).integrable_comp_of_integrable hu).integrableOn
    ((mp_nsmul hn).integrable_comp_of_integrable hv).integrableOn

theorem norm_pasted {u v : T d → E} {C D : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ C) (hv : ∀ x, ‖v x‖ ≤ D)
    (k : Frequency d) (t : ℝ) (s : UnitAddCircle) (n : ℕ) (x : T d) :
    ‖pasted u v k t s n x‖ ≤ max C D := by
  unfold pasted
  split
  · exact (hu _).trans (le_max_left _ _)
  · exact (hv _).trans (le_max_right _ _)

theorem tendsto_integral_pasted (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {u v : T d → ℝ} {C D : ℝ} (hu : Integrable u volume) (hv : Integrable v volume)
    (hbu : ∀ x, ‖u x‖ ≤ C) (hbv : ∀ x, ‖v x‖ ≤ D)
    (hn : ∀ j, N j ≠ 0) (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun j => ∫ x, pasted u v k t (s j) (N j) x)
      atTop (𝓝 (t * (∫ x, u x) + (1-t) * (∫ x, v x))) := by
  have hb (x : T d) : ‖(u - v) x‖ ≤ C + D :=
    (norm_sub_le _ _).trans (add_le_add (hbu x) (hbv x))
  have h := (tendsto_slabAverage hk ht (hu.sub hv) hb hn hN hs).add
    (tendsto_const_nhds (x := ∫ x, v x))
  simp only [Pi.sub_apply, integral_sub hu hv] at h
  have hr : t * ((∫ x, u x) - (∫ x, v x)) + (∫ x, v x) =
      t * (∫ x, u x) + (1-t) * (∫ x, v x) := by ring
  rw [hr] at h
  apply h.congr'
  filter_upwards with j
  rw [← repetition_integral (hn j) hv]
  let g (x : T d) := u (N j • x) - v (N j • x)
  have hg : Integrable g volume := (mp_nsmul (hn j)).integrable_comp_of_integrable (hu.sub hv)
  unfold slabAverage
  have hv' : Integrable (fun x => v (N j • x)) volume :=
    (mp_nsmul (hn j)).integrable_comp_of_integrable hv
  rw [← integral_add (hg.indicator (measurableSet_slab k t (s j))) hv']
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ slab k t (s j) <;> simp [pasted, g, h]

theorem wave_square_integrable {z : Wave d} (hz : MemLp z 2 volume) :
    Integrable (fun x => ‖z x‖ ^ 2) volume := by
  exact (show MemLp z ((2 : ℕ) : ENNReal) volume by simpa using hz).integrable_norm_pow
    (by decide)

theorem memLp_pasted {u v : Wave d} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (k : Frequency d) (t : ℝ) (s : UnitAddCircle)
    {n : ℕ} (hn : n ≠ 0) : MemLp (pasted u v k t s n) 2 volume :=
  MemLp.piecewise (measurableSet_slab k t s).nullMeasurableSet
    ((hu.comp_measurePreserving (mp_nsmul hn)).restrict _)
    ((hv.comp_measurePreserving (mp_nsmul hn)).restrict _)

theorem tendsto_wave_move (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {u v : Wave d} (hu : Continuous u) (hv : Continuous v)
    (hn : ∀ j, N j ≠ 0) (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun j => ∫ x, ‖pasted u v k t (s j) (N j) x - pasted u v k t s₀ (N j) x‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hb := norm_pasted (fun x => hC x (mem_univ x)) (fun x => hD x (mem_univ x))
  let F (j : ℕ) := pasted u v k t (s j) (N j) - pasted u v k t s₀ (N j)
  have hm (j : ℕ) (r : UnitAddCircle) : MemLp (pasted u v k t r (N j)) 2 volume :=
    memLp_pasted (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) k t r (hn j)
  have he : Tendsto (fun j => ∫ x, ‖F j x‖ ^ 2) atTop (𝓝 (∫ _x : T d, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (max C D + max C D)^2)
    · exact fun j => (wave_square_integrable ((hm j (s j)).sub (hm j s₀))).1
    · exact integrable_const _
    · intro j
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (hb k t _ _ x) (hb k t _ _ x))
    · filter_upwards [slab_stable hk ht s₀] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hs.eventually hx] with j hj
      simp [F, pasted, hj]
  simpa only [integral_zero, F, Pi.sub_apply] using he

end Milton.Bounds
