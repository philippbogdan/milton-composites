import Milton.P9.Bed
import Milton.P9.Motion

/-! A single open periodic neighborhood carries every compatible
motion of the core and the finitely many compact pieces. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set
open scoped InnerProductSpace

private theorem array_period {d : ℕ} {L : Lattice d} {a x : X d}
    (n : Fin d → ℤ) (hx : x ∈ shifted L a)
    (hn : x + L (fun k => ↑(n k)) ∈ shifted L a) :
    x + L (fun k => ↑(n k)) = x :=
  (shifted_rep_self hn).symm.trans ((shifted_rep_periodic L a n x).trans (shifted_rep_self hx))

/-- The core has translation zero. Pieces of the shifted period may
touch each other or an arbitrary period copy of the core. -/
theorem rigid_array {d : ℕ} {β α : Type} [Fintype β]
    {L : Lattice d} {a : X d} {R : Submodule ℝ (V d)}
    (A : Set (X d)) (K : β → Set (X d)) (q : α → Bar d) (s t : α → β)
    (ha : IsCompact A) (hs : A ⊆ openPeriod L)
    (hk : ∀ i, IsCompact (K i)) (hi : ∀ i, K i ⊆ shifted L a)
    (hlo : ∀ j z, z ∈ barBox d → z (q j).i ≤ -3/4 → (q j).point z ∈ K (s j))
    (hhi : ∀ j z, z ∈ barBox d → 3/4 ≤ z (q j).i → (q j).point z ∈ K (t j))
    (hm : ∀ E ∈ Rᗮ, ∃ Y : β → X d,
      (∀ i j, ∀ x ∈ K i, x ∈ K j → Y i = Y j) ∧
      (∀ i, ∀ x ∈ A, ∀ n : Fin d → ℤ, x + L (fun k => ↑(n k)) ∈ K i →
        Y i = linearPart E (L (fun k => ↑(n k)))) ∧
      ∀ j, (Y (t j) - Y (s j)) ⬝ᵥ (q j).b = 0) :
    RigidBed R L (A ∪ ⋃ i, K i) q := by
  let J (i : Option β) := i.elim A K
  have hc : ∀ i, IsCompact (J i) := by
    rintro (_|i)
    · exact ha
    · exact hk i
  obtain ⟨U,ho,hper,hsub,hbuild⟩ := rigid_motion L J hc
  have hu : A ∪ ⋃ i, K i ⊆ U :=
    union_subset (hsub none) (iUnion_subset (fun i => hsub (some i)))
  refine ⟨U,ho,hper,hu,?_⟩
  intro E hE
  obtain ⟨Y,hsame,hcore,hbar⟩ := hm E hE
  let Z (i : Option β) := i.elim (0 : X d) Y
  have hz : compatibleMotion L J E Z := by
    rintro (_|i) (_|l) x hx n hn
    · have h : x + L (fun k => ↑(n k)) = x :=
        array_period (a := 0) n (by rw [shifted_zero]; exact hs hx)
          (by rw [shifted_zero]; exact hs hn)
      have he : L (fun k => ↑(n k)) = 0 := add_left_cancel (h.trans (add_zero x).symm)
      rw [he]
      rw [show linearPart E 0 = 0 from (Motion.gradientMap E).map_zero,add_zero]
    · change Y l = 0 + _
      rw [zero_add]
      exact hcore l x hx n hn
    · let b := fun k => (↑(n k) : ℝ)
      have hneg : (fun k => (↑((-n) k) : ℝ)) = -b := by
        funext k
        simp [b]
      have hh : x + L b + L (fun k => (↑((-n) k) : ℝ)) ∈ K i := by
        rw [hneg,map_neg,add_neg_cancel_right]
        exact hx
      have he := hcore i _ hn (-n) hh
      rw [hneg,map_neg] at he
      change (0 : X d) = Y i + linearPart E (L b)
      rw [he]
      change (0 : X d) = Motion.gradientMap E (-(L b)) + Motion.gradientMap E (L b)
      rw [map_neg,neg_add_cancel]
    · have h := array_period n (hi i hx) (hi l hn)
      have he : L (fun k => ↑(n k)) = 0 := add_left_cancel (h.trans (add_zero x).symm)
      rw [h] at hn
      change Y l = Y i + _
      rw [hsame i l x hx hn,he]
      rw [show linearPart E 0 = 0 from (Motion.gradientMap E).map_zero,add_zero]
  obtain ⟨w,hsm,hw,hzero,hy⟩ := hbuild E Z hz
  refine ⟨w,hsm,hw,hzero,?_⟩
  intro j
  refine ⟨Y (s j), Y (t j) - Y (s j), hbar j, ?_⟩
  intro z hz
  constructor
  · intro h
    exact hy (some (s j)) _ (hlo j z hz h)
  · intro h
    rw [add_sub_cancel]
    exact hy (some (t j)) _ (hhi j z hz h)

end Milton.P9
