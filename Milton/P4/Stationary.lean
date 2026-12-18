import Milton.Common.TreeCorrector
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Positivity

/-!
The finite tree always has an exact minimizing electric field. We solve
the positive definite finite system on all compatible fluctuations, so
no uniform bound on the number of splitting directions is necessary.
-/
noncomputable section
namespace Milton.P4.Tree
open Milton.Transport
open Milton.Transport.Tree

abbrev T := Transport.Tree 3
abbrev Load := X 3 1

def pair : Form 3 1 := LinearMap.mk₂ ℝ
  (fun (x y : Load) => x 0 ⬝ᵥ y 0)
  (by intro x y z; exact add_dotProduct _ _ _)
  (by intro c x y; exact smul_dotProduct c (x 0) (y 0))
  (by intro x y z; exact dotProduct_add _ _ _)
  (by intro c x y; exact dotProduct_smul c (x 0) (y 0))

theorem pair_comm (F G : Load) : pair F G = pair G F := dotProduct_comm (F 0) (G 0)

theorem pair_same (F : Load) : pair F F = ∑ i, F 0 i ^ 2 := by
  change (∑ i, F 0 i * F 0 i) = _
  simp only [sq]

theorem pair_nonneg (F : Load) : 0 ≤ pair F F := by
  rw [pair_same]
  positivity

theorem pair_eq_zero {F : Load} (h : pair F F = 0) : F = 0 := by
  rw [pair_same] at h
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (F 0 i))).mp h
  funext j i
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hj]
  exact sq_eq_zero_iff.mp (hx i (Finset.mem_univ i))

variable {a : T}

theorem avg_eq_zero {f : a.Leaf → ℝ} (ha : a.Valid) (hf : ∀ i, 0 ≤ f i)
    (hz : a.avg f = 0) (i : a.Leaf) : f i = 0 := by
  induction a with
  | leaf => exact hz
  | node n θ l r il ir =>
    rcases ha with ⟨_,hθ,hθ',hl,hr⟩
    have h1 := sub_pos.mpr hθ'
    have hp := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hθ.le (avg_nonneg hl (fun j => hf (.inl j))))
      (mul_nonneg h1.le (avg_nonneg hr (fun j => hf (.inr j))))).mp hz
    cases i with
    | inl j => exact il hl (fun j => hf (.inl j)) ((mul_eq_zero.mp hp.1).resolve_left hθ.ne') j
    | inr j => exact ir hr (fun j => hf (.inr j)) ((mul_eq_zero.mp hp.2).resolve_left h1.ne') j

theorem leaf_finite (a : T) : Finite a.Leaf := by
  induction a with
  | leaf => exact inferInstanceAs (Finite Unit)
  | node n θ l r il ir => exact inferInstanceAs (Finite (l.Leaf ⊕ r.Leaf))

def grad (a : T) : Submodule ℝ (a.Leaf → Load) where
  carrier := {u | a.Compatible 0 u}
  add_mem' := by
    intro u v hu hv
    change a.Compatible 0 (fun i => u i + v i)
    simpa only [zero_add] using (Compatible.add hu hv)
  zero_mem' := a.compatible_const _
  smul_mem' := by
    intro c u hu
    change a.Compatible 0 (fun i => c • u i)
    simpa only [smul_zero] using Compatible.smul hu c

def Sol (a : T) (j : a.Leaf → Load) : Prop :=
  ∀ u : a.Leaf → Load, a.Compatible 0 u → a.avg (fun i => pair (j i) (u i)) = 0

theorem Sol.add {j k : a.Leaf → Load} (hj : Sol a j) (hk : Sol a k) :
    Sol a (fun i => j i + k i) := by
  intro u hu
  simp only [map_add, LinearMap.add_apply, avg_add, hj u hu, hk u hu, add_zero]

theorem Sol.sub {j k : a.Leaf → Load} (hj : Sol a j) (hk : Sol a k) :
    Sol a (fun i => j i - k i) := by
  intro u hu
  simp only [map_sub, LinearMap.sub_apply, avg_sub, hj u hu, hk u hu, sub_zero]

theorem Sol.smul {j : a.Leaf → Load} (hj : Sol a j) (c : ℝ) :
    Sol a (fun i => c • j i) := by
  intro u hu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, avg_smul, hj u hu, mul_zero]

theorem sol_const (a : T) (F : Load) : Sol a (fun _ => F) := by
  intro u hu
  rw [hu.avg_linear, map_zero]

def form (a : T) (k : a.Leaf → ℝ) : LinearMap.BilinForm ℝ (a.Leaf → Load) :=
  LinearMap.mk₂ ℝ (fun u v => a.avg (fun i => k i * pair (u i) (v i)))
    (by intro x y z; simp only [Pi.add_apply, map_add, LinearMap.add_apply, mul_add, avg_add])
    (by intro c x y
        simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          mul_left_comm _ c, avg_smul])
    (by intro x y z; simp only [Pi.add_apply, map_add, mul_add, avg_add])
    (by intro c x y
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm _ c, avg_smul])

theorem form_pos {k : a.Leaf → ℝ} (ha : a.Valid) (hk : ∀ i, 0 < k i)
    {u : a.Leaf → Load} (he : form a k u u = 0) : u = 0 := by
  funext i
  apply pair_eq_zero
  have h := avg_eq_zero (f := fun j => k j * pair (u j) (u j))
    ha (fun j => mul_nonneg (hk j).le (pair_nonneg _)) he i
  exact (mul_eq_zero.mp h).resolve_left (hk i).ne'

theorem solve {k : a.Leaf → ℝ} (ha : a.Valid) (hk : ∀ i, 0 < k i) (F : Load) :
    ∃ u : a.Leaf → Load, a.Compatible F u ∧ Sol a (fun i => k i • u i) := by
  classical
  let := leaf_finite a
  let : Fintype a.Leaf := Fintype.ofFinite _
  let B := form a k
  let G := grad a
  have hn : (B.restrict G).Nondegenerate := by
    constructor
    · intro u hu
      exact Subtype.ext (form_pos ha hk (hu u))
    · intro u hu
      exact Subtype.ext (form_pos ha hk (hu u))
  let v : a.Leaf → Load := fun _ => F
  obtain ⟨w, hw⟩ := ((B.restrict G).toDual hn).surjective ((B v).domRestrict G)
  refine ⟨fun i => F - w.val i, ?_, ?_⟩
  · have hg : a.Compatible 0 w.val := w.property
    simpa only [sub_zero] using (a.compatible_const F).sub hg
  · intro u hu
    have h : B w.val u = B v u := DFunLike.congr_fun hw (⟨u, hu⟩ : G)
    have he : B (v - w.val) u = 0 := by
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact he

end Milton.P4.Tree
