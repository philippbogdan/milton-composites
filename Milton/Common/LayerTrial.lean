import Milton.Common.LayerLimit
import Milton.Common.Periodic.Modes

/-!
Construct compatible comparison fields for one physical pair of slabs.
The coarse jump and the two child fluctuations are approximated separately.
Their means add exactly.
-/

noncomputable section
namespace Milton.Bounds
open Milton.Elastic MeasureTheory Set Filter
open scoped Topology Classical
attribute [local instance] circle_haar

variable {d : ℕ} {σ : Sign} {F G : V d}

def waveErr (u v : Wave d) := ∫ x, ‖u x - v x‖ ^ 2

theorem waveErr_sum {u v z y : Wave d} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hz : MemLp z 2 volume) (hy : MemLp y 2 volume) :
    waveErr (u+v) (z+y) ≤ 2 * waveErr u z + 2 * waveErr v y := by
  have h₁ : Integrable (fun x => ‖u x - z x‖ ^ 2) volume :=
    wave_square_integrable (hu.sub hz)
  have h₂ : Integrable (fun x => ‖v x - y x‖ ^ 2) volume :=
    wave_square_integrable (hv.sub hy)
  unfold waveErr
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono (wave_square_integrable ((hu.add hv).sub (hz.add hy)))
    ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  intro x
  simp only [Pi.add_apply, add_sub_add_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖u x - z x‖ - ‖v x - y x‖)]

theorem waveErr_trans {u v w : Wave d} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    waveErr u w ≤ 2 * waveErr u v + 2 * waveErr v w := by
  have h := waveErr_sum hu hv hv hw
  unfold waveErr at *
  simpa only [Pi.add_apply, add_sub_add_comm, sub_add_sub_cancel] using h

def Approximable (σ : Sign) (F : V d) (z : ℕ → Wave d) : Prop :=
  (∀ j, MemLp (z j) 2 volume) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ w, trial (cube d) σ F w ∧ waveErr (z j) w < δ

theorem Approximable.add {u v : ℕ → Wave d} (hu : Approximable σ F u)
    (hv : Approximable σ G v) : Approximable σ (F+G) (u+v) := by
  refine ⟨fun j => (hu.1 j).add (hv.1 j), ?_⟩
  intro δ hδ
  filter_upwards [hu.2 (δ/4) (by linarith), hv.2 (δ/4) (by linarith)] with j hj hj'
  obtain ⟨z, hz, he⟩ := hj
  obtain ⟨y, hy, he'⟩ := hj'
  refine ⟨z+y, hz.add hy, (waveErr_sum (hu.1 j) (hv.1 j) hz.memLp hy.memLp).trans_lt ?_⟩
  linarith

theorem Approximable.transfer {u v : ℕ → Wave d} (hu : Approximable σ F u)
    (hv : ∀ j, MemLp (v j) 2 volume)
    (he : Tendsto (fun j => waveErr (v j) (u j)) atTop (𝓝 0)) :
    Approximable σ F v := by
  refine ⟨hv, ?_⟩
  intro δ hδ
  filter_upwards [hu.2 (δ/4) (by linarith), he.eventually (gt_mem_nhds
    (show 0 < δ/4 by linarith))] with j hj hj'
  obtain ⟨z, hz, herr⟩ := hj
  exact ⟨z, hz, (waveErr_trans (hv j) (hu.1 j) hz.memLp).trans_lt (by linarith)⟩

/-- Auxiliary free-field approximation statements. Proofs are separate
from their use in the laminate below. -/
def SlabDensity (d : ℕ) : Prop :=
  ∀ (σ : Sign) (F G : V d) (k : Frequency d), k ≠ 0 →
    symbol σ (frequency (cube d) k) (F-G) →
    ∀ S : Set UnitAddCircle, MeasurableSet S →
    ∀ t : ℝ, volume.real S = t → ∀ δ : ℝ, 0 < δ →
    ∃ z, trial (cube d) σ (t • F + (1-t) • G) z ∧
      (∫ x, ‖(if dotCircle k x ∈ S then F else G) - z x‖ ^ 2) < δ

def LocalDensity (d : ℕ) : Prop :=
  ∀ (σ : Sign) (z : Wave d) (A : Set (T d)), MeasurableSet A →
    trial (cube d) σ 0 z → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∃ w, trial (cube d) σ 0 w ∧
      (∫ x, ‖(if x ∈ A then z (n • x) else 0) - w x‖ ^ 2) < δ

variable {N : ℕ → ℕ} {k : Frequency d} {t : ℝ} {s : ℕ → UnitAddCircle}
    {s₀ : UnitAddCircle} {u v : Wave d}

theorem approximate_step (h : SlabDensity d) (hk : k ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (s : UnitAddCircle)
    (hFG : symbol σ (frequency (cube d) k) (F-G)) :
    Approximable σ (t • F + (1-t) • G)
      (fun _ => fun x => if x ∈ slab k t s then F else G) := by
  have hm := measurableSet_slab k t s
  refine ⟨fun _ => MemLp.piecewise hm.nullMeasurableSet (memLp_const _) (memLp_const _), ?_⟩
  intro δ hδ
  let S := (fun x : UnitAddCircle => x + s) ⁻¹' arc t
  have hS := (measurableSet_arc t).preimage (measurePreserving_add_right volume s).measurable
  have hr : volume.real S = t :=
    ((measurePreserving_add_right volume s).measureReal_preimage
      (measurableSet_arc t).nullMeasurableSet).trans (arc_volume ht)
  exact Eventually.of_forall fun _ => h σ F G k hk hFG S hS t hr δ hδ

theorem approximate_cutoff (h : LocalDensity d) (hu : trial (cube d) σ F u)
    (hn : ∀ j, N j ≠ 0) (hN : Tendsto N atTop atTop)
    {A : Set (T d)} (hA : MeasurableSet A) :
    Approximable σ 0 (fun j x => if x ∈ A then (u (N j • x) - F) else 0) := by
  let z := u - (fun _ => F)
  have hz : trial (cube d) σ 0 z := trial_zero_iff.mpr hu
  refine ⟨fun j => MemLp.piecewise hA.nullMeasurableSet
    ((hz.memLp.comp_measurePreserving (mp_nsmul (hn j))).restrict _) (memLp_const _), ?_⟩
  intro δ hδ
  exact hN.eventually (h σ z A hA hz δ hδ)

theorem approximate_pasted (hc : SlabDensity d) (hl : LocalDensity d) (hk : k ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : ∀ j, N j ≠ 0) (hN : Tendsto N atTop atTop)
    (hs : Tendsto s atTop (𝓝 s₀))
    (hFG : symbol σ (frequency (cube d) k) (F-G))
    (hu : trial (cube d) σ F u) (hv : trial (cube d) σ G v) :
    Approximable σ (t • F + (1-t) • G) (fun j => pasted u v k t (s j) (N j)) := by
  have hm := measurableSet_slab k t s₀
  have ha := ((approximate_step hc hk ht s₀ hFG).add
    (approximate_cutoff hl hu hn hN hm)).add (approximate_cutoff hl hv hn hN hm.compl)
  rw [add_zero, add_zero] at ha
  have he : Approximable σ (t • F + (1-t) • G) (fun j => pasted u v k t s₀ (N j)) := by
    convert ha using 1
    funext j x
    by_cases h : x ∈ slab k t s₀ <;> simp [pasted, h]
  exact he.transfer (fun j => memLp_pasted hu.memLp hv.memLp _ _ _ (hn j))
    (tendsto_wave_move hk ht hu.continuous hv.continuous hn hs)

end Milton.Bounds
