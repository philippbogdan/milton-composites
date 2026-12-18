import Milton.P8.PatchMeasure

/-! Two homothetic copies of an insert fit in opposite corners of a
patch. Neither needs to disappear when the proportions are varied.
All lengths are strictly positive, including at the parameter endpoints. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set
variable {d : ℕ} {L : Lattice d}

namespace Tune

def length (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t
def anchor (t : ℝ) (b : Bool) : X d := fun _ => if b then 1-t else 0

theorem length_pos {t : ℝ} (ht : 0 < t) (hu : t < 1) (b : Bool) :
    0 < length t b := by cases b <;> simp [length,ht,hu]

theorem length_lt {t : ℝ} (ht : 0 < t) (hu : t < 1) (b : Bool) :
    length t b < 1 := by cases b <;> simp [length,ht,hu]

theorem map_closed {t : ℝ} (ht : 0 < t) (hu : t < 1) (b : Bool)
    {x : X d} (hx : x ∈ closedCube d) :
    anchor t b + length t b • x ∈ closedCube d := by
  have h (i : Fin d) :
      0 ≤ (anchor t b + length t b • x : X d) i ∧ (anchor t b + length t b • x : X d) i ≤ 1 := by
    have h0 : 0 ≤ x i := hx.1 i
    have h1 : x i ≤ 1 := hx.2 i
    have h2 := mul_le_mul_of_nonneg_left h1 (length_pos ht hu b).le
    have h3 := mul_nonneg (length_pos ht hu b).le h0
    cases b <;> simp only [anchor,length,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,ite_false,ite_true] at * <;> constructor <;> linarith
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem map_open {t : ℝ} (ht : 0 < t) (hu : t < 1) (b : Bool)
    {x : X d} (hx : x ∈ openCube d) :
    anchor t b + length t b • x ∈ openCube d := by
  apply mem_openCube.mpr
  intro i
  obtain ⟨h0,h1⟩ := mem_openCube.mp hx i
  have h2 := mul_lt_mul_of_pos_left h1 (length_pos ht hu b)
  have h3 := mul_pos (length_pos ht hu b) h0
  cases b <;> simp only [anchor,length,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Bool.false_eq_true,ite_false,ite_true] at * <;> constructor <;> linarith

end Tune

namespace Patch

variable (q : Patch L) {t : ℝ} (ht : 0 < t) (hu : t < 1) (b : Bool)

def corner (ht : 0 < t) (hu : t < 1) (b : Bool) : Patch L where
  base := q.place (Tune.anchor t b)
  side := q.side * Tune.length t b
  side_pos := mul_pos q.side_pos (Tune.length_pos ht hu b)
  inside := by
    intro x hx
    rw [place, add_assoc, mul_smul, ← smul_add]
    exact q.inside _ (Tune.map_closed ht hu b hx)

theorem place_corner (x : X d) :
    (q.corner ht hu b).place x = q.place (Tune.anchor t b + Tune.length t b • x) := by
  simp only [place, corner, add_assoc, mul_smul, smul_add]

theorem share_corner :
    (q.corner ht hu b).share = q.share * Tune.length t b ^ d := by
  rw [share_eq,share_eq]
  change (q.side * Tune.length t b)^d / _ = _
  rw [mul_pow]
  ring

theorem corner_region_subset : (q.corner ht hu b).region ⊆ q.region := by
  rintro _ ⟨x,hx,rfl⟩
  rw [q.place_corner]
  exact ⟨_,Tune.map_open ht hu b hx,rfl⟩

theorem corners_disjoint (hd : 0 < d) :
    Disjoint (q.corner ht hu false).region (q.corner ht hu true).region := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  rw [q.place_corner, q.place_corner] at he
  let i : Fin d := ⟨0,hd⟩
  have hc := congrFun (q.homeo.injective he) i
  change 1 - t + t * y i = 0 + (1 - t) * x i at hc
  have hlow := mul_lt_mul_of_pos_left (mem_openCube.mp hx i).2 (sub_pos.mpr hu)
  have hhigh := mul_pos ht (mem_openCube.mp hy i).1
  linarith

theorem pairwise_corner {ι : Type} (hd : 0 < d) (p : ι → Patch L)
    (hp : Pairwise fun i j => Disjoint (p i).region (p j).region)
    {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hu : ∀ i, z i < 1) :
    Pairwise fun i j : ι × Bool =>
      Disjoint ((p i.1).corner (hz i.1) (hu i.1) i.2).region
        ((p j.1).corner (hz j.1) (hu j.1) j.2).region := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases hne : i = j
  · subst j
    cases a <;> cases b
    · exact (h rfl).elim
    · exact (p i).corners_disjoint (hz i) (hu i) hd
    · exact ((p i).corners_disjoint (hz i) (hu i) hd).symm
    · exact (h rfl).elim
  · exact (hp hne).mono ((p i).corner_region_subset (hz i) (hu i) a)
      ((p j).corner_region_subset (hz j) (hu j) b)

end Patch
end Milton.P8
