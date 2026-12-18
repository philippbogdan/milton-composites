import Milton.P9.Offsets
import Milton.P9.ClearanceProof
import Milton.P9.Corridors
import Milton.P9.Ports

/-!
# Arrangement of the face columns and connectors

The primary offsets and width are fixed before choosing the size of
the period. At each period the corridors and their connector centers
are fixed before choosing the size of the stress perturbations.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set
variable {d M : ℕ} {κ : Type} {B w : ℝ} {L : Lattice d}

structure Pitch (d : ℕ) (κ : Type) (B w : ℝ) where
  bound : 1 ≤ B
  pos : 0 < w
  short : w < 1/64
  t : Fin d → Fin d
  s : Fin d → Fin d
  u : κ × Bool × Bool → ℝ
  ht : ∀ i, t i ≠ i
  hs : ∀ i, s i ≠ i
  hst : ∀ i, s i ≠ t i
  opposite : ∀ k a, u (k,a,false) + u (k,a,true) = 0
  small : ∀ j, |u j| ≤ 1/8
  narrow : (6*B+1)*w < 1/32
  spacing : ∀ j k, j ≠ k → 4*((6*B+1)*w) < |u j - u k|

namespace Pitch

variable (P : Pitch d κ B w)

include P in
theorem radius : 0 < (6*B+1)*w := mul_pos (by linarith [P.bound]) P.pos

include P in
theorem bar_radius : 0 < w/16 := div_pos P.pos (by norm_num)

def lane (k : κ) (j : MainSlot d M) : Lane d M (κ × Bool × Bool) :=
  ⟨j.2.1,j.2.2.1,k,j.1,j.2.2.2⟩

def socket (j : Lane d M (κ × Bool × Bool)) : κ × Option (Fin d) :=
  (j.2.2.1,some j.1)

def start (j : κ × Fin d) : κ × Option (Fin d) := (j.1,none)

def finish (j : κ × Fin d) : κ × Option (Fin d) := (j.1,some j.2)

def station (k : κ) (j : SpokeSlot d) : (κ × Fin d) × Option (Fin d) :=
  ((k,j.1),j.2)

theorem lane_injective :
    Function.Injective (fun j : κ × MainSlot d M => lane j.1 j.2) := by
  let inv := fun j : Lane d M (κ × Bool × Bool) =>
    ((j.2.2.1,(j.2.2.2.1,⟨j.1,j.2.1,j.2.2.2.2⟩)) : κ × MainSlot d M)
  exact Function.LeftInverse.injective (g := inv) (fun _ => rfl)

theorem station_injective :
    Function.Injective (fun j : κ × SpokeSlot d => station j.1 j.2) := by
  let inv := fun j : (κ × Fin d) × Option (Fin d) => (j.1.1,j.1.2,j.2)
  exact Function.LeftInverse.injective (g := inv) (fun _ => rfl)

def center (k : κ) (j : MainSlot d M) : X d := anchor P.t P.u (lane k j)

theorem centers (k : κ) (a : Bool) (i : Fin d) (l : FaceTile M i) :
    P.center k (a,⟨i,l,false⟩) + P.center k (a,⟨i,l,true⟩) =
      (2:ℝ) • tileCenter i l M := by
  simp only [center,anchor,lane,add_add_add_comm (tileCenter i l M) _ (tileCenter i l M),
    ← add_smul,P.opposite,zero_smul,add_zero,two_smul]

end Pitch

structure Placement (P : Pitch d κ B w) (M : ℕ) (L : Lattice d) where
  U : Set (X d)
  chamber : Chamber P.t P.s P.u w ((6*B+1)*w) M U
  clear : Clearance L P.t P.u w ((6*B+1)*w) M
  v : ℝ
  size : v ≤ w
  o : (κ × Fin d) × Option (Fin d) → X d
  r : κ × Fin d → Option (Fin d) → ℝ
  K : κ × Option (Fin d) → Set (X d)
  T : κ × Option (Fin d) → Set (X d)
  mass : ∀ j, (∑ n, r j n) = 1
  moment : ∀ j, (∑ n, r j n • o (j,n)) = facePoint M j.2
  path : Corridor P.t P.u w ((6*B+1)*w) B (Pitch.socket (M := M))
    Prod.snd Pitch.start Pitch.finish v o K T

theorem place [Fintype κ] (hd : 3 ≤ d) (P : Pitch d κ B w) (hM : 4 ≤ M)
    (hL : ∀ x, L x = (M:ℝ) • x) : Nonempty (Placement P M L) := by
  obtain ⟨U,h⟩ := chamber_exists hd hM P.t P.s P.ht P.hs P.hst P.u P.small
    P.pos P.short P.radius P.narrow P.spacing
  have hc := clearance h P.ht P.pos P.short hM P.radius hL
  have hs (j : κ × Fin d) : Pitch.start j ≠ Pitch.finish j := by
    simp [Pitch.start,Pitch.finish]
  have hn (l : κ × Option (Fin d)) :
      ∃ j, l = Pitch.start j ∨ l = Pitch.finish j := by
    rcases l with ⟨k,_|i⟩
    · exact ⟨(k,⟨0,by omega⟩),Or.inl rfl⟩
    · exact ⟨(k,i),Or.inr rfl⟩
  obtain ⟨v,o,r,K,T,hv,hm,hm',hp⟩ := corridors hd h P.pos P.short hM P.bound rfl P.pos
    Pitch.socket Prod.snd (fun j : κ × Fin d => facePoint M j.2)
    Pitch.start Pitch.finish hs hn
  exact ⟨⟨U,h,hc,v,hv,o,r,K,T,hm,hm',hp⟩⟩

end Milton.P9
