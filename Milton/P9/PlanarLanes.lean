import Milton.P9.PlanarLayout

/-!
# The half-tile collars

Each face is divided into consecutive half tiles. The first starts
away from the corner and the last extends to the next face. Trimming
the internal edges leaves gaps for tangential bars. One shifted square
contains every rigid piece, including the two collars sharing a corner.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Set
variable {g : Size} {i : I} {x : Pt}

def lane (g : Size) (k : Fin g.n) (σ : Bool) : ℝ := k.val + shift σ

theorem shift_bounds (σ : Bool) : 0 ≤ shift σ ∧ shift σ ≤ 1/2 := by
  cases σ <;> norm_num [shift]

theorem lane_bounds (g : Size) (k : Fin g.n) (σ : Bool) :
    0 ≤ lane g k σ ∧ lane g k σ + 1/2 ≤ g.M := by
  have hk : (k.val:ℝ) + 1 ≤ g.M := by unfold Size.M; exact_mod_cast k.isLt
  exact ⟨add_nonneg (Nat.cast_nonneg _) (shift_bounds σ).1,by
    unfold lane
    linarith [(shift_bounds σ).2]⟩

theorem lane_order (g : Size) (k k' : Fin g.n) (σ σ' : Bool) :
    (k = k' ∧ σ = σ') ∨ lane g k σ + 1/2 ≤ lane g k' σ' ∨
      lane g k' σ' + 1/2 ≤ lane g k σ := by
  have h (j l : Fin g.n) (a b : Bool) (hj : j < l) : lane g j a + 1/2 ≤ lane g l b := by
    have hj' : (j.val:ℝ) + 1 ≤ l.val := by
      exact_mod_cast (show j.val+1 ≤ l.val from hj)
    unfold lane
    linarith [(shift_bounds a).2,(shift_bounds b).1]
  rcases lt_trichotomy k k' with he|rfl|he
  · exact Or.inr (Or.inl (h _ _ _ _ he))
  · cases σ <;> cases σ' <;> norm_num [lane,shift]
  · exact Or.inr (Or.inr (h _ _ _ _ he))

theorem lane_exists (g : Size) (t : ℕ) (ht : t < 2*g.n) :
    ∃ (k : Fin g.n) (σ : Bool), lane g k σ = (t:ℝ)/2 := by
  let k : Fin g.n := ⟨t/2,by omega⟩
  rcases (show t = 2*k.val ∨ t = 2*k.val+1 from by simp only [k]; omega) with he|he
  · have he' : (t:ℝ) = 2*k.val := by exact_mod_cast he
    exact ⟨k,false,by norm_num [lane,shift]; linarith⟩
  · have he' : (t:ℝ) = 2*k.val+1 := by exact_mod_cast he
    exact ⟨k,true,by norm_num [lane,shift]; linarith⟩

theorem start_bounds (g : Size) (k : Fin g.n) (σ : Bool) :
    1/8 ≤ start g k σ ∧ lane g k σ + g.ρ/2 ≤ start g k σ := by
  unfold start lane
  split
  · next h =>
      obtain ⟨hk,rfl⟩ := h
      simp [hk,shift,Size.ρ]
      linarith [g.tiny]
  · next h =>
      refine ⟨?_,le_rfl⟩
      cases σ
      · have hk : 1 ≤ (k.val:ℝ) := by
          exact_mod_cast (show 1 ≤ k.val from Nat.one_le_iff_ne_zero.mpr (fun he => h ⟨he,rfl⟩))
        linarith [(shift_bounds false).1,g.rpos]
      · have hk : 0 ≤ (k.val:ℝ) := Nat.cast_nonneg _
        norm_num [shift]
        linarith [g.rpos]

theorem stop_bounds (g : Size) (k : Fin g.n) (σ : Bool) :
    stop g k σ ≤ g.M + g.b' ∧ lane g k σ + 1/2 - g.ρ/2 ≤ stop g k σ := by
  have hb : 0 < g.b' := by unfold Size.b' Size.ρ; linarith [g.pos]
  have hu := (lane_bounds g k σ).2
  unfold stop
  split
  · exact ⟨le_rfl,by linarith [g.rpos]⟩
  · exact ⟨by unfold lane at hu; linarith [g.rpos],le_rfl⟩

theorem lane_mem (g : Size) (k : Fin g.n) (σ : Bool) {y : ℝ}
    (ha : 1/8 ≤ y) (hl : lane g k σ + g.ρ/2 ≤ y)
    (hr : y ≤ lane g k σ + 1/2 - g.ρ/2) :
    y ∈ Icc (start g k σ) (stop g k σ) := by
  refine ⟨?_,hr.trans (stop_bounds g k σ).2⟩
  unfold start
  split
  · exact ha
  · exact hl

theorem collar_gap {k k' : Fin g.n} {σ σ' : Bool}
    (h : lane g k σ + 1/2 ≤ lane g k' σ') : stop g k σ < start g k' σ' := by
  have hu := (lane_bounds g k' σ').2
  have hlast : ¬(k.val+1 = g.n ∧ σ = true) := by
    rintro ⟨he,rfl⟩
    have hM : (k.val:ℝ) + 1 = g.M := by unfold Size.M; exact_mod_cast he
    norm_num [lane,shift] at h hu
    linarith
  rw [stop]
  split
  · next h => exact (hlast h).elim
  have hl := (start_bounds g k' σ').2
  unfold lane at h hl
  linarith [g.rpos]

theorem collar_unique {k k' : Fin g.n} {σ σ' : Bool}
    (h : x ∈ collar g i k σ) (h' : x ∈ collar g i k' σ') : k = k' ∧ σ = σ' := by
  rcases lane_order g k k' σ σ' with he|he|he
  · exact he
  · exact ((collar_gap he).not_ge (h'.2.1.trans h.2.2)).elim
  · exact ((collar_gap he).not_ge (h.2.1.trans h'.2.2)).elim

theorem collar_corner {k : Fin g.n} {σ : Bool}
    (h : x ∈ collar g i k σ) (hx : |x (perp i) - g.M| ≤ g.b') : σ = true := by
  cases σ
  · have hn : stop g k false = k.val + 1/2 - g.ρ/2 := by simp [stop,shift]
    have hk : (k.val:ℝ) + 1 ≤ g.M := by unfold Size.M; exact_mod_cast k.isLt
    have ht := h.2.2
    rw [hn] at ht
    have hu := (abs_le.mp hx).1
    unfold Size.b' at hu
    exfalso
    linarith [g.tiny,g.rpos]
  · rfl

theorem collar_block {k : Fin g.n} {σ : Bool} (hx : x ∈ collar g i k σ) :
    x ∉ g.block := by
  intro h
  have hl := (abs_le.mp hx.1).1
  have hu := (Size.mem_block.mp h i).2
  unfold Size.b' at hl
  unfold Size.b at hu
  linarith [g.rpos]

theorem piece_stay (g : Size) (a : Patch g) :
    piece g a ⊆ shifted g.L (fun _ => 8*g.a) := by
  rw [g.shifted_eq]
  intro x hx
  apply Size.mem_square.mpr
  intro j
  rcases a with _|⟨i,k,σ⟩
  · obtain ⟨hl,hu⟩ := Size.mem_block.mp hx j
    unfold Size.b at hl hu
    constructor <;> linarith [g.pos,g.rpos]
  · change x ∈ collar g i k σ at hx
    rcases dir_cases i j with rfl|rfl
    · obtain ⟨hl,hu⟩ := abs_le.mp hx.1
      unfold Size.b' at hl hu
      constructor <;> linarith [g.two,g.tiny,g.rpos]
    · have hl := (start_bounds g k σ).1.trans hx.2.1
      have hu := hx.2.2.trans (stop_bounds g k σ).1
      unfold Size.b' at hu
      constructor <;> linarith [g.tiny,g.rpos]

theorem piece_compact (g : Size) (a : Patch g) : IsCompact (piece g a) := by
  apply compact_of_shifted (piece_stay g a)
  rcases a with _|⟨i,k,σ⟩
  · exact isClosed_Icc
  · exact (isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const).inter
      (isClosed_Icc.preimage (continuous_apply (perp i)))

end Milton.P9.Planar.Diag
