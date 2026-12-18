import Milton.P9.PlanarLineLayout

/-!
# Rigid pieces for a single retained planar stress

There are two collars and two arms. An arm can meet its own collar.
All rigid pieces lie in the same shifted period, so there is no extra
compatibility condition across a translate.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set

variable {g : Size} {x : Pt} {i j : I} {u v : Bool}

theorem arm_bounds (hx : x ∈ arm g i) (j : I) :
    x j - g.M ∈ Icc (-1/8) (4*g.a) := by
  fin_cases i <;> fin_cases j <;>
    simp [arm,cut,Size.ρ] at hx ⊢ <;>
    rcases hx with ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    constructor <;> linarith [g.pos]

theorem arm_axis (hx : x ∈ arm g i) : g.M < x i := by
  fin_cases i <;> simp [arm,cut,Size.ρ] at hx ⊢
  · linarith [hx.1.1,g.pos]
  · linarith [hx.2.1,g.pos]

theorem arm_unique (ha : x ∈ arm g i) (hb : x ∈ arm g j) : i = j := by
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp [arm] at ha hb
    linarith [ha.1.1,ha.1.2,hb.1.1,hb.1.2,g.rpos]

theorem side_out (hx : x ∈ piece g (some (i,u))) : g.M - g.b < x i := by
  cases u
  · change x ∈ collar g i at hx
    have h := (abs_le.mp hx.1).1
    unfold Size.b' at h
    unfold Size.b
    linarith [g.rpos]
  · have h := arm_axis (i := i) hx
    unfold Size.b
    linarith [g.pos,g.rpos]

theorem face_unique (ha : x ∈ collar g i) (hb : x ∈ piece g (some (j,v))) : i = j := by
  rcases dir_cases i j with he|he
  · exact he.symm
  subst j
  have h := side_out hb
  unfold Size.b Size.ρ at h
  linarith [ha.2.2,g.tiny]

theorem side_unique (ha : x ∈ piece g (some (i,u))) (hb : x ∈ piece g (some (j,v))) :
    i = j := by
  cases u
  · exact face_unique ha hb
  cases v
  · exact (face_unique hb ha).symm
  · exact arm_unique ha hb

theorem piece_stay (g : Size) (a : Patch) :
    piece g a ⊆ shifted g.L (fun _ => 8*g.a) := by
  rw [g.shifted_eq]
  intro x hx
  apply Size.mem_square.mpr
  intro j
  rcases a with _|⟨i,_|_⟩
  · obtain ⟨hl,hu⟩ := Size.mem_block.mp hx j
    unfold Size.b at hl hu
    constructor <;> linarith [g.pos,g.rpos]
  · change x ∈ collar g i at hx
    rcases dir_cases i j with rfl|rfl
    · obtain ⟨hl,hu⟩ := abs_le.mp hx.1
      unfold Size.b' at hl hu
      constructor <;> linarith [g.two,g.tiny,g.rpos]
    · constructor <;> linarith [hx.2.1,hx.2.2,g.tiny,g.pos]
  · obtain ⟨hl,hu⟩ := arm_bounds (i := i) hx j
    constructor <;> linarith [g.pos,g.tiny,g.two]

theorem piece_compact (g : Size) (a : Patch) : IsCompact (piece g a) := by
  apply compact_of_shifted (piece_stay g a)
  rcases a with _|⟨i,_|_⟩
  · exact isClosed_Icc
  · exact (isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const).inter
      (isClosed_Icc.preimage (continuous_apply (perp i)))
  · change IsClosed (arm g i)
    unfold arm
    split <;>
      exact (isClosed_Icc.preimage ((continuous_apply 0).sub continuous_const)).inter
        (isClosed_Icc.preimage ((continuous_apply 1).sub continuous_const))

def motion (T : I → Pt) : Patch → Pt
  | none => 0
  | some (i,_) => T i

theorem same_motion (T : I → Pt) {a b : Patch} (ha : x ∈ piece g a) (hb : x ∈ piece g b) :
    motion T a = motion T b := by
  rcases a with _|⟨i,u⟩ <;> rcases b with _|⟨j,v⟩
  · rfl
  · exact ((side_out hb).not_ge (Size.mem_block.mp ha j).2).elim
  · exact ((side_out ha).not_ge (Size.mem_block.mp hb i).2).elim
  · exact congrArg T (side_unique ha hb)

theorem compatible (g : Size) (E : V 2) (T : I → Pt) :
    compatibleMotion g.L (piece g) E (motion T) := by
  intro a b x ha n hb
  have he := shifted_rep_eq (n := n) (piece_stay g b hb)
  rw [shifted_rep_self (piece_stay g a ha)] at he
  have hz : g.L (fun j => ↑(n j)) = 0 := by
    apply add_left_cancel (a := x)
    rw [add_zero,← he]
  rw [← he] at hb
  rw [hz,show linearPart E 0 = 0 by funext j; simp [linearPart],add_zero]
  exact same_motion T hb ha

end Milton.P9.Planar.Single
