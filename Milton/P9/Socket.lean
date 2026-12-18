import Milton.P9.Pitch
import Milton.P9.Orientation
import Milton.P9.Services

/-!
# Primary and secondary windows of a generator

Window locations depend only on the spacing and on the corridors.
The slopes, and hence the actual bar centers inside the protected
regions, depend on the design. The two sorts use separate width scales.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set
variable {d M : ℕ} {κ : Type} {B w η : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d} {s : κ → V d}

namespace Pitch
open Axis

def main (P : Pitch d κ B w) (k : κ) (D : Design R S) (h : Orientation D B η)
    (j : MainSlot d M) : Window d :=
  ⟨j.2.1,P.center k j,w,w/16,P.bar_radius,
    direction j.2.1 (D.lo η j.1 j.2.1),direction j.2.1 (D.hi j.1 j.2.1),
    normal (h.lower _ _).ne,normal (h.upper _ _).ne⟩

theorem fits (k : κ) (D : Design R S) (h : Orientation D B η) (j : MainSlot d M) :
    (P.main k D h j).Fits B :=
  ⟨P.pos,le_rfl,P.bound,(h.lower _ _).slope,(h.upper _ _).slope⟩

theorem slab_casing (i : Fin d) (o : X d) :
    slab i o w B (-6) 6 ⊆ casing i o w ((6*B+1)*w) := by
  intro x hx
  exact ⟨abs_le.mpr ⟨by simpa only [neg_mul] using hx.1.1,hx.1.2⟩,hx.2⟩

theorem casing_large (i : Fin d) (o : X d) {ρ : ℝ} (hρ : 0 < ρ) :
    casing i o w ρ ⊆ casing i o w (2*ρ) :=
  fun _ hx => ⟨hx.1,fun j hj => (hx.2 j hj).trans (by linarith)⟩

end Pitch

namespace Placement
open Pitch

variable (Q : Placement P M L)
theorem radius : 0 < Q.v/16 := div_pos Q.path.radius (by norm_num)

def spoke (k : κ) (D : Design R S) (j : SpokeSlot d) : Window d :=
  ⟨j.1,Q.o (station k j),Q.v,Q.v/16,Q.radius,D.spoke j.1,D.spoke j.1,D.axis j.1,D.axis j.1⟩

def window (k : κ) (D : Design R S) (h : Orientation D B η) : Slot d M → Window d :=
  Sum.elim (P.main k D h) (Q.spoke k D)

def windows (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η)
    (j : κ × Slot d M) : Window d := Q.window j.1 (D j.1) (h j.1) j.2

def closed (l : κ × Option (Fin d)) := closure (Q.T l)

def extra := ⋃ l, Q.closed l

def base (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η) :=
  bulk d M w ∪ (Q.extra ∪ ⋃ j, (Q.windows D h j).solid B)

variable (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η)

theorem fits (j : κ × Slot d M) : (Q.windows D h j).Fits B := by
  rcases j with ⟨k,j|j⟩
  · exact Pitch.fits k (D k) (h k) j
  · exact ⟨Q.path.radius,le_rfl,P.bound,(h k).spoke j.1,(h k).spoke j.1⟩

theorem narrow (j : (κ × Slot d M) × Bool) : (arrayBar (Q.windows D h) j).r ≤ 1 := by
  have hh : (Q.windows D h j.1).w ≤ w := by
    rcases j with ⟨⟨k,j|j⟩,b⟩
    · exact le_rfl
    · exact Q.size
  have hr := (Q.fits D h j.1).radius
  have hl : (Q.windows D h j.1).r ≤ 1 := by linarith [P.short]
  rcases j with ⟨i,_|_⟩ <;> exact hl

theorem separate :
    Pairwise fun i j => Disjoint ((Q.windows D h i).zone B) ((Q.windows D h j).zone B) := by
  rintro ⟨k,i|i⟩ ⟨l,j|j⟩ he
  · have hn : lane k i ≠ lane l j := fun e => he
      (congrArg (fun z : κ × MainSlot d M => ((z.1,Sum.inl z.2) : κ × Slot d M))
        (lane_injective (a₁ := (k,i)) (a₂ := (l,j)) e))
    exact (Q.chamber.separate hn).mono
      ((slab_casing _ _).trans (casing_large _ _ P.radius))
      ((slab_casing _ _).trans (casing_large _ _ P.radius))
  · exact (Q.path.free (station l j) (lane k i)).symm.mono_left (slab_casing _ _)
  · exact (Q.path.free (station k i) (lane l j)).mono_right (slab_casing _ _)
  · have hn : station k i ≠ station l j := fun e => he
      (congrArg (fun z : κ × SpokeSlot d => ((z.1,Sum.inr z.2) : κ × Slot d M))
        (station_injective (a₁ := (k,i)) (a₂ := (l,j)) e))
    exact Q.path.apart hn

end Placement
end Milton.P9
