import Milton.Common.LayerCompact
import Milton.Common.Periodic.Effective
import Milton.Common.TwoPhase

/-!
The phase fraction may change when the two children have different compositions.
We first derive the layer theorems with the three Fourier approximation steps
listed explicitly. The final theorems discharge them in Common.Lamination.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Set

variable {d : ℕ} {A : Family d}

theorem bounds_of_good (hg : ∃ h, ∀ W, A W → Good W h) :
    IsCompact (pairs A) ∧ (∀ p ∈ pairs A, inverses p.1 p.2) ∧ realizesAll A := by
  obtain ⟨h,hw⟩ := hg
  have hb : ∀ p K W, A W → effective K W p → Bracket (max 1 h) p := by
    intro p K W hW he
    rw [max_eq_right (hw W hW).1]
    exact effective_bracket (hw W hW) he
  exact ⟨compact_pairs _ (le_max_left ..) hb, inverses_of_mem _ (le_max_left ..) hb,
    realizesAll_of_good hw⟩

structure LayerDensity (d : ℕ) : Prop where
  slab : SlabDensity d
  localize : LocalDensity d
  cube : ∀ A : Family d, (∃ h, ∀ W, A W → Good W h) → Stable A →
    pairs A = closure (cubeLayoutPairs A)

theorem LayerDensity.crystal_mixable (hl : LayerDensity d) {C S : Tensor d}
    (hc : IsCompact (pairs (crystal C S)))
    (hg : ∃ h, ∀ W, crystal C S W → Good W h)
    (hs : Stable (crystal C S)) :
    mixable (pairs (crystal C S)) := by
  intro p hp q hq k hk t ht
  have h := hl.cube _ hg hs
  exact layer_of_density hl.slab hl.localize (crystal_closedMix C S t)
    hs hs hc (bounds_of_good hg).2.2 hg hg hg h h hk ht hp hq

variable {κ₁ μ₁ κ₂ μ₂ f g t : ℝ}

theorem LayerDensity.twoPhase_layer (hl : LayerDensity d)
    (hd : 0 < d) (hκ₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    {A B : Pair d}
    (hA : A ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f))
    (hB : B ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ g))
    {k : Frequency d} (hk : k ≠ 0) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ R ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ (t*f+(1-t)*g)), layerOK A B R k t := by
  have h := twoPhase_good_stable hd hκ₁ hμ₁ hκ₂ hμ₂
  let r := t * f + (1 - t) * g
  obtain ⟨hc, -, hr⟩ := bounds_of_good (h r).1
  exact layer_of_density hl.slab hl.localize (twoPhase_closedMix d κ₁ μ₁ κ₂ μ₂ f g ht)
    (h f).2 (h g).2 hc hr (h f).1 (h g).1 (h r).1
    (hl.cube _ (h f).1 (h f).2) (hl.cube _ (h g).1 (h g).2) hk ht hA hB

theorem LayerDensity.twoPhase_mixable (hl : LayerDensity d)
    (hd : 0 < d) (hκ₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    (f : ℝ) : mixable (pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f)) := by
  intro p hp q hq k hk t ht
  have h := hl.twoPhase_layer hd hκ₁ hμ₁ hκ₂ hμ₂ hp hq hk ht
  rwa [show t*f + (1-t)*f = f by ring] at h

end Milton.Bounds
