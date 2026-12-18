import Milton.Common.Compact

/-! Compactness and the two constant-load bounds identify a limiting
inverse pair even when the favorable trial index depends on the load. -/
noncomputable section
namespace Milton.Bounds
open Milton.Elastic Milton.P8 Set Filter
open scoped Topology

variable {d : ℕ}

/-- Equality follows from order in both stiffness and compliance. -/
theorem eq_of_pair_le {p q : Pair d} (hp : inverses p.1 p.2) (hq : inverses q.1 q.2)
    (hle : ∀ σ F, quad (pick q σ) F ≤ quad (pick p σ) F) : q = p := by
  have hc : q.1 = p.1 := by
    apply ContinuousLinearMap.ext
    intro F
    apply (hq.fenchel_eq F (p.1 F)).mp
    exact le_antisymm
      ((add_le_add (hle .plus F) (hle .minus (p.1 F))).trans_eq
        ((hp.fenchel_eq F (p.1 F)).mpr rfl)) (hq.fenchel _ _)
  refine Prod.ext hc ?_
  apply ContinuousLinearMap.ext
  intro F
  apply pd_injective hp.1
  rw [(hp.2.2 F).2, ← hc, (hq.2.2 F).2]

theorem mem_of_eventual_upper {p : Pair d} {s : Set (Pair d)}
    (hc : IsCompact s) (hi : ∀ q ∈ s, inverses q.1 q.2) (hp : inverses p.1 p.2)
    (u : ℕ → Pair d) (hu : ∀ᶠ n in atTop, u n ∈ s)
    (he : ∀ σ F δ, 0 < δ → ∀ᶠ n in atTop,
      quad (pick (u n) σ) F ≤ quad (pick p σ) F + δ) : p ∈ s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have hs (n : ℕ) : u (n+N) ∈ s := hN _ (Nat.le_add_left _ _)
  obtain ⟨q,hq,φ,hφ,hl⟩ := hc.tendsto_subseq hs
  have ht : Tendsto (fun n => φ n + N) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hφ.tendsto_atTop
  have hle (σ) (F) : quad (pick q σ) F ≤ quad (pick p σ) F := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hlim := (((continuous_quad F).comp (continuous_pick σ)).tendsto q).comp hl
    exact le_of_tendsto hlim (ht.eventually (he σ F δ hδ))
  exact eq_of_pair_le hp (hi q hq) hle ▸ hq

end Milton.Bounds
