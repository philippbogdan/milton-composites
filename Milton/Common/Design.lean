import Milton.Common.Sphere

/-!
Explicit fourth-moment rules. A line and its negative give the same
responses. In the plane use the two axes and the two diagonals. In
space use the three axes and all four unoriented body diagonals.
-/

noncomputable section
namespace Milton.Bounds.Spherical
open Milton.Elastic
open scoped InnerProductSpace

def planeFreq : Fin 4 → Frequency 2 :=
  ![![1,0], ![0,1], ![1,1], ![1,-1]]

set_option maxHeartbeats 750000 in
def planeRule : Design 2 4 where
  cost := fun _ => 1/4
  freq := planeFreq
  pos := by intro; norm_num
  mass := by norm_num
  nonzero := by decide
  second := by
    intro v w
    norm_num [Fin.sum_univ_succ, planeFreq, axis, frequency, cube, lengthSq, dot]
    ring
  fourth := by
    intro X Y
    rw [inner_eq_sum]
    norm_num [Fin.sum_univ_succ, planeFreq, axis, frequency, cube, lengthSq, contraction,
      traction, trace]
    rw [X.property (Fin.succ 0) 0, Y.property (Fin.succ 0) 0]
    ring

def spaceFreq : Fin 7 → Frequency 3 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]]

def spaceCost : Fin 7 → ℝ := ![2/15, 2/15, 2/15, 3/20, 3/20, 3/20, 3/20]

set_option maxHeartbeats 1800000 in
def spaceRule : Design 3 7 where
  cost := spaceCost
  freq := spaceFreq
  pos := by intro i; fin_cases i <;> norm_num [spaceCost]
  mass := by norm_num [spaceCost,Fin.sum_univ_succ]
  nonzero := by decide
  second := by
    intro v w
    norm_num [Fin.sum_univ_succ, spaceFreq, spaceCost, axis, frequency, cube, lengthSq, dot]
    ring
  fourth := by
    intro X Y
    rw [inner_eq_sum]
    norm_num [Fin.sum_univ_succ, spaceFreq, spaceCost, axis, frequency, cube, lengthSq,
      contraction, traction, trace]
    rw [X.property (Fin.succ 0) 0, X.property (Fin.succ (Fin.succ 0)) 0, X.property (Fin.succ (Fin.succ 0)) (Fin.succ 0),
        Y.property (Fin.succ 0) 0, Y.property (Fin.succ (Fin.succ 0)) 0, Y.property (Fin.succ (Fin.succ 0)) (Fin.succ 0)]
    ring

theorem design_exists {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∃ N, Nonempty (Design d N) := by
  rcases hd with rfl|rfl
  · exact ⟨4, ⟨planeRule⟩⟩
  · exact ⟨7, ⟨spaceRule⟩⟩

end Milton.Bounds.Spherical
