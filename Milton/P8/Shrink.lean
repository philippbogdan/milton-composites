import Milton.P8.PatchMeasure
import Mathlib.Tactic.Linarith

/-!
A common centered rescaling preserves disjoint interiors. At a strict
rescaling the whole closed cube lies inside its former open interior.
-/

noncomputable section
namespace Milton.P8.Patch
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {L : Lattice d} (q : Patch L)

def centeredMap (a : ℝ) (x : X d) : X d :=
  (fun _ => (1-a)/2) + a • x

private theorem centered_apply (a : ℝ) (x : X d) (i : Fin d) :
    centeredMap a x i = (1-a)/2 + a*x i := rfl

private theorem centered_closed {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {x : X d} (hx : x ∈ closedCube d) : centeredMap a x ∈ closedCube d := by
  constructor
  · intro i
    change 0 ≤ (1-a)/2 + a*x i
    exact add_nonneg (div_nonneg (sub_nonneg.mpr ha') zero_le_two) (mul_nonneg ha.le (hx.1 i))
  · intro i
    change (1-a)/2 + a*x i ≤ 1
    have h : x i ≤ 1 := hx.2 i
    nlinarith

private theorem centered_open {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {x : X d} (hx : x ∈ openCube d) : centeredMap a x ∈ openCube d := by
  rw [mem_openCube] at hx ⊢
  intro i
  rw [centered_apply]
  exact ⟨add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr ha') zero_le_two) (mul_pos ha (hx i).1),
    by nlinarith [(hx i).2]⟩

private theorem centered_strict {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {x : X d} (hx : x ∈ closedCube d) : centeredMap a x ∈ openCube d := by
  rw [mem_openCube]
  intro i
  rw [centered_apply]
  have hi : x i ≤ 1 := hx.2 i
  exact ⟨add_pos_of_pos_of_nonneg (half_pos (sub_pos.mpr ha')) (mul_nonneg ha.le (hx.1 i)),
    by nlinarith⟩

/-- Shrink towards the center, with positive scale at most one. -/
def shrink (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : Patch L where
  base := q.place (fun _ => (1-a)/2)
  side := q.side * a
  side_pos := mul_pos q.side_pos ha
  inside x hx := by
    rw [place, add_assoc, mul_smul, ← smul_add]
    exact q.inside _ (centered_closed ha ha' hx)

variable (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)

theorem place_shrink (x : X d) :
    (q.shrink a ha ha').place x = q.place (centeredMap a x) := by
  simp only [place, shrink, centeredMap, smul_add, add_assoc, mul_smul]

theorem side_shrink : (q.shrink a ha ha').side = q.side * a := rfl

theorem share_shrink : (q.shrink a ha ha').share = a^d * q.share := by
  rw [share_eq, side_shrink, share_eq, mul_pow]
  ring

theorem shrink_subset : (q.shrink a ha ha').region ⊆ q.region := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨centeredMap a x, centered_open ha ha' hx, (q.place_shrink a ha ha' x).symm⟩

theorem closed_shrink_subset (h : a < 1) :
    (q.shrink a ha ha').place '' closedCube d ⊆ q.region := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨centeredMap a x, centered_strict ha h hx, (q.place_shrink a ha ha' x).symm⟩

theorem shrink_one : q.shrink 1 zero_lt_one le_rfl = q := by
  unfold shrink
  simp only [place, show (fun _ : Fin d => ((1 : ℝ)-1)/2) = (0 : X d) by ext; simp, smul_zero, add_zero, mul_one]

lemma shrink_disjoint {q q' : Patch L} (h : Disjoint q.region q'.region) :
    Disjoint (q.shrink a ha ha').region (q'.shrink a ha ha').region :=
  h.mono (q.shrink_subset a ha ha') (q'.shrink_subset a ha ha')

end Milton.P8.Patch
