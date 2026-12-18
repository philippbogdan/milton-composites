import Milton.P9.WindowLevels
import Milton.P9.RigidArray
import Milton.P9.Services

/-! Label every compact set and all three parts of each window by
translations. The levels agree at every point of contact, including
contacts with neighboring translates of the central body. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set
open scoped InnerProductSpace

namespace Layout

variable {d : ℕ} {β α : Type}

abbrev Index (β α : Type) := β ⊕ (α × Fin 3)

def piece (K : β → Set (X d)) (W : α → Window d) (B : ℝ) : Index β α → Set (X d)
  | .inl l => K l
  | .inr (j,s) => (W j).part B s

def value (Y : β → X d) (f g h : α → X d) : Index β α → X d
  | .inl l => Y l
  | .inr (j,s) => if s = 0 then f j else if s = 1 then g j else h j

def low (β : Type) (j : α × Bool) : Index β α :=
  .inr (j.1,if j.2 then 1 else 0)

def high (β : Type) (j : α × Bool) : Index β α :=
  .inr (j.1,if j.2 then 2 else 1)

theorem assemble (K : β → Set (X d)) (W : α → Window d) (B : ℝ) :
    (⋃ l, piece K W B l) = (⋃ l, K l) ∪ ⋃ j, (W j).solid B := by
  ext x
  rw [mem_iUnion,mem_union,mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨l|⟨j,s⟩,hx⟩
    · exact Or.inl ⟨l,hx⟩
    · refine Or.inr ⟨j,?_⟩
      rw [← Window.parts_union]
      exact mem_iUnion.mpr ⟨s,hx⟩
  · rintro (⟨l,hx⟩|⟨j,hx⟩)
    · exact ⟨.inl l,hx⟩
    · rw [← Window.parts_union,mem_iUnion] at hx
      obtain ⟨s,hs⟩ := hx
      exact ⟨.inr (j,s),hs⟩

end Layout

open Layout in
theorem layout_motion {d M : ℕ} {β κ ι : Type} [Fintype β] [Fintype κ] [Fintype ι]
    {L : Lattice d} {R : Submodule ℝ (V d)} {w B : ℝ}
    (K : β → Set (X d)) (W : κ × ι → Window d)
    (hc : IsCompact (bulk d M w)) (hk : ∀ l, IsCompact (K l))
    (hd : Pairwise fun l j => Disjoint (K l) (K j))
    (hb : ∀ l, Disjoint (K l) (orbit L (bulk d M w)))
    (hw : WindowArray L M w B (bulk d M w ∪ ((⋃ l, K l) ∪ ⋃ j, (W j).solid B))
      (⋃ l, K l) W)
    (hm : ∀ E ∈ Rᗮ, ∃ (Y : β → X d) (f g h : κ × ι → X d),
      (∀ j, (g j - f j) ⬝ᵥ (W j).m = 0 ∧ (h j - g j) ⬝ᵥ (W j).l = 0) ∧
      (∀ j l, ∀ x ∈ K l, x ∈ (W j).zone B →
        let z := x (W j).i - (W j).o (W j).i
        (z ≤ -(3/4)*(W j).w ∧ Y l = f j) ∨
        (|z| ≤ (W j).w/4 ∧ Y l = g j) ∨
        ((3/4)*(W j).w ≤ z ∧ Y l = h j)) ∧
      ∀ j, ∀ x ∈ bulk d M w, ∀ n : Fin d → ℤ,
        let y := L (fun k => ↑(n k))
        let u := x + y
        let z := u (W j).i - (W j).o (W j).i
        u ∈ (W j).zone B →
          (z ≤ -(3/4)*(W j).w ∧ f j = linearPart E y) ∨
          ((3/4)*(W j).w ≤ z ∧ h j = linearPart E y)) :
    RigidBed R L (bulk d M w ∪ ((⋃ l, K l) ∪ ⋃ j, (W j).solid B)) (arrayBar W) := by
  rw [← assemble]
  apply rigid_array _ _ _ (low β) (high β) hc hw.bulk_inside (a := baseShift d w)
  · rintro (l|⟨j,s⟩)
    · exact hk l
    · exact (hw.fits j).compact_part s
  · rintro (l|⟨j,s⟩)
    · exact (subset_iUnion K l).trans hw.extra_inside
    · exact ((W j).part_subset B s).trans (hw.inside j)
  · rintro ⟨j,b⟩
    cases b
    · exact (hw.fits j).cuts.left
    · exact (hw.fits j).cuts.last
  · rintro ⟨j,b⟩
    cases b
    · exact (hw.fits j).cuts.first
    · exact (hw.fits j).cuts.right
  · intro E hE
    obtain ⟨Y,f,g,h,hbar,hK,hbulk⟩ := hm E hE
    have hmeet {l j s x} (hl : x ∈ K l) (hx : x ∈ (W j).part B s) :
        Y l = value Y f g h (.inr (j,s)) := by
      have he := (hw.fits j).level_part hx
      rcases hK j l x hl ((W j).part_subset B s hx) with ⟨hz,hy⟩|⟨hz,hy⟩|⟨hz,hy⟩
      · rw [← he,(hw.fits j).level_low hz]
        exact hy
      · rw [← he,(hw.fits j).level_middle hz]
        exact hy
      · rw [← he,(hw.fits j).level_high hz]
        exact hy
    refine ⟨value Y f g h,?_,?_,?_⟩
    · rintro (l|⟨j,s⟩) (l'|⟨j',s'⟩) x hx hx'
      · have he : l = l' := by
          by_contra h
          exact disjoint_left.mp (hd h) hx hx'
        rw [he]
      · exact hmeet (l := l) (j := j') (s := s') hx hx'
      · exact (hmeet (l := l') (j := j) (s := s) hx' hx).symm
      · have he : j = j' := by
          by_contra hn
          exact disjoint_left.mp (hw.separate hn)
            ((W j).part_subset B s hx) ((W j').part_subset B s' hx')
        subst j'
        have hs : s = s' := ((hw.fits j).level_part (s := s) (x := x) hx).symm.trans
          ((hw.fits j).level_part hx')
        rw [hs]
    · rintro (l|⟨j,s⟩) x hx n hu
      · exact False.elim (disjoint_left.mp (hb l) hu
          ((orbit_per L _ n x).mpr (subset_orbit _ _ hx)))
      · have he := (hw.fits j).level_part (s := s)
          (x := x + L (fun k => ↑(n k))) hu
        rcases hbulk j x hx n ((W j).part_subset B s hu) with ⟨hz,hy⟩|⟨hz,hy⟩
        · rw [← he,(hw.fits j).level_low hz]
          exact hy
        · rw [← he,(hw.fits j).level_high hz]
          exact hy
    · rintro ⟨j,b⟩
      cases b
      · exact (hbar j).1
      · exact (hbar j).2

end Milton.P9
