import Milton.P9.Socket

/-!
# Periodic clearance and the shared rigid subset

The primary sleeves avoid every translated core. Their two bar regions
also avoid the larger bulk, as do all connectors. The open corridors
meet each sleeve only at its prescribed levels, away from the bars.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 Set Pitch
variable {d M : ℕ} {κ : Type} {B w η : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {s : κ → V d}
  (Q : Placement P M L) (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η)

theorem inside (j : κ × Slot d M) :
    (Q.windows D h j).zone B ⊆ shifted L (baseShift d w) := by
  rcases j with ⟨k,j|j⟩
  · exact (slab_casing _ _).trans (Q.clear.primary (lane k j))
  · exact (Q.path.spoke (station k j)).trans Q.clear.gap_inside

include Q in
theorem gap_core {x : X d} (hx : x ∈ gap d M w) : x ∉ orbit L (core d M w) :=
  fun ht => disjoint_left.mp Q.clear.gap_clear hx (orbit_mono Q.clear.core_inside ht)

theorem core_clear (j : κ × Slot d M) (x) (hx : x ∈ (Q.windows D h j).zone B) :
    x ∉ orbit L (core d M w) := by
  rcases j with ⟨k,j|j⟩
  · exact disjoint_left.mp (Q.clear.core_clear (lane k j)) (slab_casing _ _ hx)
  · exact Q.gap_core (Q.path.spoke (station k j) hx)

theorem bars_clear (j : (κ × Slot d M) × Bool) (x) (hx : x ∈ (arrayBar (Q.windows D h) j).region) :
    x ∉ orbit L (bulk d M w) := by
  obtain ⟨hi,_,hs⟩ := (Q.fits D h j.1).cleared j.2 hx
  rcases j with ⟨⟨k,j|j⟩,b⟩
  · apply Q.clear.center_clear (lane k j) x (slab_casing _ _ hi)
    rw [← Q.clear.center (lane k j)]
    exact hs
  · exact disjoint_left.mp Q.clear.gap_clear (Q.path.spoke (station k j) hi)

theorem extra_gap : Q.extra ⊆ gap d M w := iUnion_subset Q.path.stay

theorem closed_clear (l : κ × Option (Fin d)) :
    Disjoint (Q.closed l) (orbit L (bulk d M w)) :=
  Q.clear.gap_clear.mono_left (Q.path.stay l)

theorem extra_clear (j : (κ × Slot d M) × Bool) :
    Disjoint Q.extra (arrayBar (Q.windows D h) j).region := by
  apply disjoint_left.mpr
  intro x hv hx
  obtain ⟨l,hl⟩ := mem_iUnion.mp hv
  obtain ⟨hi,ht,hs⟩ := (Q.fits D h j.1).cleared j.2 hx
  rcases j with ⟨⟨k,j|j⟩,b⟩
  · exact (not_le.mpr ht) (Q.path.primary (lane k j) l x hl (slab_casing _ _ hi)).2
  · rcases Q.path.ends (station k j) l x hl hi with h₁|h₂
    · exact (not_le.mpr (abs_lt.mp hs).1) (by rw [← neg_mul]; exact h₁.2)
    · exact (not_le.mpr (abs_lt.mp hs).2) h₂.2

theorem array : WindowArray L M w B (Q.base D h) Q.extra (Q.windows D h) := by
  exact ⟨Q.clear.bulk_inside,fun _ hx => Or.inl hx,Q.clear.core_inside,
    Q.fits D h,Q.separate D h,Q.inside D h,
    fun j _ hx => Or.inr (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)),
    Q.core_clear D h,Q.bars_clear D h,Q.extra_gap.trans Q.clear.gap_inside,
    fun _ hx => Or.inr (Or.inl hx),fun _ hx => Q.gap_core (Q.extra_gap hx),Q.extra_clear D h⟩

theorem compact [Fintype κ] : IsCompact (Q.base D h) :=
  Q.clear.bulk_compact.union ((isCompact_iUnion Q.path.bounded).union
    (isCompact_iUnion fun j => (Q.fits D h j).compact))

end Milton.P9.Placement
