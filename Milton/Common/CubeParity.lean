import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A cubical parity lemma for the multidimensional intermediate value theorem.
For each small cube, sum over its faces modulo two. Applying the boundary
operation twice gives zero by interchanging the two discarded axes. This
yields an index that vanishes when a coordinate color is constant on the
cube. Summing the index on the grid leaves exactly one exterior contribution.
-/

namespace Milton.CubeParity
open Finset

variable {ι : Type} [DecidableEq ι]

abbrev Point (ι : Type) := ι → ℕ
abbrev Form (ι : Type) := Finset ι → Point ι → ZMod 2
abbrev Colors (ι : Type) := ι → Point ι → ZMod 2

def step (i : ι) (x : Point ι) : Point ι := fun j => x j + if j = i then 1 else 0

theorem step_comm (i j : ι) (x : Point ι) : step i (step j x) = step j (step i x) := by
  funext k
  exact Nat.add_right_comm _ _ _

def boundary (a : Form ι) : Form ι := fun s x =>
  ∑ i ∈ s, (a (s.erase i) (step i x) + a (s.erase i) x)

private theorem cancel_pairs (s : Finset ι) (v : ι → ι → ZMod 2)
    (hv : ∀ i j, v i j = v j i) : ∑ i ∈ s, ∑ j ∈ s.erase i, v i j = 0 := by
  rw [← sum_sigma s (fun i => s.erase i) (fun a => v a.1 a.2)]
  apply sum_involution (fun a _ => ⟨a.2,a.1⟩)
  · intro a _
    exact (congrArg (v a.1 a.2 + ·) (hv a.2 a.1)).trans (CharTwo.add_self_eq_zero _)
  · intro a ha _ he
    exact (mem_erase.mp (mem_sigma.mp ha).2).1 (congrArg Sigma.fst he)
  case g_mem =>
    intro a ha
    obtain ⟨h1,h2⟩ := mem_sigma.mp ha
    obtain ⟨hne,hj⟩ := mem_erase.mp h2
    rw [mem_sigma]
    exact ⟨hj,mem_erase.mpr ⟨hne.symm,h1⟩⟩
  case hg₄ =>
    intro a _
    rfl

theorem boundary_boundary (a : Form ι) (s : Finset ι) (x : Point ι) :
    boundary (boundary a) s x = 0 := by
  simp only [boundary, ← sum_add_distrib]
  apply cancel_pairs
  intro i j
  rw [erase_right_comm (a := i) (b := j), step_comm j i]
  ac_rfl

def index (c : Colors ι) : List ι → Form ι
  | [] => fun _ _ => 1
  | i :: l => boundary (fun s x => c i x * index c l s x)

theorem boundary_index (c : Colors ι) (l : List ι) (s : Finset ι) (x : Point ι) :
    boundary (index c l) s x = 0 := by
  cases l with
  | nil => simp [index, boundary, CharTwo.add_self_eq_zero]
  | cons i l => exact boundary_boundary _ _ _

/-- Vertices of the unit cube with lower vertex x and moving axes s. -/
def Vertex (s : Finset ι) (x y : Point ι) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0

variable {s : Finset ι} {i j : ι} {x y : Point ι}

theorem vertex_self (s : Finset ι) (x : Point ι) : Vertex s x x :=
  fun _ => ⟨le_rfl, Nat.le_add_right _ _⟩

theorem vertex_step (hi : i ∈ s) (x : Point ι) : Vertex s x (step i x) := by
  intro j
  by_cases he : j = i
  · subst j
    simp [step,hi]
  · simp [step,he]

theorem Vertex.lower (h : Vertex (s.erase i) x y) : Vertex s x y := by
  intro j
  have hj := h j
  simp only [mem_erase] at hj
  by_cases he : j = i
  · subst j
    simp only [ne_eq, not_true_eq_false, false_and, ite_false] at hj
    exact ⟨hj.1,hj.2.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  · simpa [he] using hj

theorem Vertex.upper (hi : i ∈ s) (h : Vertex (s.erase i) (step i x) y) : Vertex s x y := by
  intro j
  have hj := h j
  by_cases he : j = i
  · subst j
    simp [step] at hj
    simp [hi]
    omega
  · simpa [step,he] using hj

theorem Vertex.fixed (hi : i ∉ s) (h : Vertex s x y) : y i = x i := by
  have hh := h i
  simp [hi] at hh
  omega

/-- A coordinate color constant on the whole face kills its index. -/
theorem index_zero_of_constant {c : Colors ι} {l : List ι} (hi : i ∈ l)
    {a : ZMod 2} (hc : ∀ y, Vertex s x y → c i y = a) : index c l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons k l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst k
      calc
        index c (i :: l) s x = a * boundary (index c l) s x := by
          rw [index, boundary, boundary, Finset.mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hc _ (vertex_step hj x), hc x (vertex_self s x), mul_add]
        _ = 0 := by rw [boundary_index, mul_zero]
    · rw [index, boundary]
      refine sum_eq_zero fun j hj => ?_
      have h₁ : index c l (s.erase j) (step j x) = 0 :=
        ih h fun y hy => hc y (hy.upper hj)
      have h₂ : index c l (s.erase j) x = 0 := ih h fun y hy => hc y hy.lower
      rw [h₁,h₂,mul_zero,mul_zero,add_zero]

variable [Fintype ι]

/-- Free coordinates are lower vertices of unit edges. Other coordinates
are frozen at the upper endpoint of the grid. -/
def grid (N : ℕ) (s : Finset ι) : Finset (Point ι) :=
  Fintype.piFinset fun i => if i ∈ s then range N else {N}

theorem mem_grid {N : ℕ} : x ∈ grid N s ↔ ∀ i, if i ∈ s then x i < N else x i = N := by
  rw [grid, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ s <;> simp [hi]

theorem mem_grid_of_mem {N : ℕ} (hx : x ∈ grid N s) (hi : i ∈ s) : x i < N := by
  simpa [hi] using mem_grid.mp hx i

theorem mem_grid_of_notMem {N : ℕ} (hx : x ∈ grid N s) (hi : i ∉ s) : x i = N := by
  simpa [hi] using mem_grid.mp hx i

omit [Fintype ι] in
private theorem step_update (x : Point ι) (i : ι) :
    step i x = Function.update x i (x i + 1) := by
  funext j
  by_cases h : j = i <;> simp [step,h]

private theorem grid_slice {N : ℕ} (hi : i ∈ s) (f : Point ι → ZMod 2) :
    ∑ x ∈ grid N s, f x =
      ∑ y ∈ grid N (s.erase i), ∑ k ∈ range N, f (Function.update y i k) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x i N, x i))
    (fun a _ => Function.update a.1 i a.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_product, mem_grid, mem_range]
    refine ⟨fun j => ?_,mem_grid_of_mem (x := x) (i := i) hx hi⟩
    by_cases h : j = i
    · simp [h]
    · simpa [h] using mem_grid.mp hx j
  · intro a ha
    obtain ⟨hy,hk⟩ := mem_product.mp ha
    apply mem_grid.mpr
    intro j
    by_cases h : j = i
    · simpa [h,hi] using mem_range.mp hk
    · simpa [h] using mem_grid.mp hy j
  · intro x _
    simp
  · rintro ⟨y,k⟩ ha
    have h := mem_grid_of_notMem (mem_product.mp ha).1 (notMem_erase i s)
    change y i = N at h
    simp only [Function.update_idem, Function.update_self, ← h, Function.update_eq_self]
  · intro x _
    simp

private theorem telescope {N : ℕ} (hi : i ∈ s) (f : Point ι → ZMod 2) :
    ∑ x ∈ grid N s, (f (step i x) + f x) =
      ∑ y ∈ grid N (s.erase i), (f y + f (Function.update y i 0)) := by
  rw [grid_slice hi]
  refine sum_congr rfl fun y hy => ?_
  have h := mem_grid_of_notMem hy (notMem_erase i s)
  have h' : Function.update y i N = y := h ▸ Function.update_eq_self i y
  have he := sum_range_sub (fun k => f (Function.update y i k)) N
  simp only [CharTwo.sub_eq_add,h'] at he
  simpa only [step_update,Function.update_self,Function.update_idem] using he

theorem total_index {N : ℕ} (c : Colors ι)
    (lo : ∀ i x, x i = 0 → c i x = 0) (hi : ∀ i x, x i = N → c i x = 1)
    (l : List ι) (hl : l.Nodup) :
    ∑ x ∈ grid N l.toFinset, index c l l.toFinset x = 1 := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil, grid, notMem_empty, ite_false, Fintype.piFinset_singleton,
      sum_singleton, index]
  | cons i l ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hne
    have hm : i ∈ (i :: l).toFinset := by simp
    simp only [index, boundary]
    rw [sum_comm, sum_eq_single_of_mem i hm]
    · rw [telescope hm (fun x => c i x * index c l ((i :: l).toFinset.erase i) x)]
      simp only [List.toFinset_cons, erase_insert hn]
      refine Eq.trans (sum_congr rfl ?_) (ih hnd)
      intro x hx
      rw [hi i x (mem_grid_of_notMem hx hn), lo i _ (Function.update_self _ _ _)]
      simp
    · intro j hj hji
      rw [telescope hj (fun x => c i x * index c l ((i :: l).toFinset.erase j) x)]
      have hjl : j ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp hj)).resolve_left hji
      refine sum_eq_zero fun x hx => ?_
      have hnj := notMem_erase j (i :: l).toFinset
      have ht : index c l ((i :: l).toFinset.erase j) x = 0 :=
        index_zero_of_constant (a := 1) hjl fun y hy =>
          hi _ _ ((hy.fixed hnj).trans (mem_grid_of_notMem hx hnj))
      have hb : index c l ((i :: l).toFinset.erase j) (Function.update x j 0) = 0 :=
        index_zero_of_constant (a := 0) hjl fun y hy =>
          lo _ _ ((hy.fixed hnj).trans (Function.update_self _ _ _))
      rw [ht,hb,mul_zero,mul_zero,add_zero]

/-- A cubical Sperner lemma. On some unit cube, every coordinate assumes
more than one color. The opposing exterior faces have prescribed colors. -/
theorem exists_multicolored {N : ℕ} (c : Colors ι)
    (lo : ∀ i x, x i = 0 → c i x = 0) (hi : ∀ i x, x i = N → c i x = 1) :
    ∃ x : Point ι, (∀ i, x i < N) ∧
      ∀ i a, ∃ y, Vertex univ x y ∧ c i y ≠ a := by
  classical
  have ht := total_index c lo hi univ.toList (nodup_toList _)
  rw [toList_toFinset] at ht
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  refine ⟨x,fun i => mem_grid_of_mem hx (mem_univ _),fun i a => ?_⟩
  by_contra! he
  exact hn (index_zero_of_constant (i := i) (by simp) he)

end Milton.CubeParity
