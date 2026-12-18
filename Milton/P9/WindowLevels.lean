import Milton.P9.Windows
import Mathlib.Tactic.FinCases

/-! The axial coordinate distinguishes the three compact pieces of
one protected column. Each piece has a unique translation label. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set

namespace Window
variable {d : ℕ} {B : ℝ} {x : X d} {g : Window d}

def part (g : Window d) (B : ℝ) (s : Fin 3) : Set (X d) :=
  if s = 0 then foot g.i g.o g.w B g.r
  else if s = 1 then waist g.i g.o g.w B g.r
  else head g.i g.o g.w B g.r

def level (g : Window d) (x : X d) : Fin 3 :=
  if x g.i - g.o g.i < -(g.w/2) then 0
  else if g.w/2 < x g.i - g.o g.i then 2
  else 1

theorem part_subset (g : Window d) (B : ℝ) (s : Fin 3) : g.part B s ⊆ g.zone B := by
  unfold part
  split
  · exact inter_subset_left
  · split <;> exact inter_subset_left

theorem parts_union (g : Window d) (B : ℝ) : (⋃ s, g.part B s) = g.solid B := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨s,hs⟩
    fin_cases s
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  · rintro ((hs|hs)|hs)
    · exact ⟨0,hs⟩
    · exact ⟨1,hs⟩
    · exact ⟨2,hs⟩

theorem Fits.compact_part (h : g.Fits B) (s : Fin 3) : IsCompact (g.part B s) := by
  fin_cases s
  · exact h.cuts.foot_compact
  · exact h.cuts.waist_compact
  · exact h.cuts.head_compact

theorem Fits.level_part (hf : g.Fits B) {s : Fin 3} (h : x ∈ g.part B s) : g.level x = s := by
  have hr := g.hr
  fin_cases s
  · have h' : x g.i - g.o g.i ≤ -(g.w/2) - (3/4)*g.r := h.2
    rw [level,ite_eq_left (by linarith)]
    rfl
  · have h' : |x g.i - g.o g.i| ≤ g.w/2 - (3/4)*g.r := h.2
    obtain ⟨hl,hh⟩ := abs_le.mp h'
    rw [level,ite_eq_right (by linarith),ite_eq_right (by linarith)]
    rfl
  · have h' : g.w/2 + (3/4)*g.r ≤ x g.i - g.o g.i := h.2
    rw [level,ite_eq_right (by linarith [hf.width]),ite_eq_left (by linarith)]
    rfl

theorem Fits.level_low (h : g.Fits B) (hx : x g.i - g.o g.i ≤ -(3/4)*g.w) :
    g.level x = 0 := by rw [level,ite_eq_left (by linarith [h.width])]

theorem Fits.level_middle (_h : g.Fits B) (hx : |x g.i - g.o g.i| ≤ g.w/4) :
    g.level x = 1 := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  rw [level,ite_eq_right (by linarith),ite_eq_right (by linarith)]

theorem Fits.level_high (h : g.Fits B) (hx : (3/4)*g.w ≤ x g.i - g.o g.i) :
    g.level x = 2 := by
  rw [level,ite_eq_right (by linarith [h.width]),ite_eq_left (by linarith [h.width])]

end Window
end Milton.P9
