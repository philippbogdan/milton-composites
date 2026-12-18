import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Planar and spatial transport. The first index of X is the potential
number. Each column is a field in d dimensions. A tree represents
a finite sequence of ideal, scale-separated lamination operations.
-/
noncomputable section
namespace Milton.Transport

abbrev X (d m : ℕ) := Fin m → Fin d → ℝ

inductive Tree (d : ℕ) where
  | leaf (b : Bool)
  | node (n : Fin d → ℝ) (θ : ℝ) (l r : Tree d)

variable {d m : ℕ}

def rankOne (n : Fin d → ℝ) (a : Fin m → ℝ) : X d m := fun j i => n i * a j

namespace Tree

def Valid : Tree d → Prop
  | leaf _ => True
  | node n θ l r => (∑ i, n i ^ 2) = 1 ∧ 0 < θ ∧ θ < 1 ∧ l.Valid ∧ r.Valid

def frac : Tree d → ℝ
  | leaf b => if b then 1 else 0
  | node _ θ l r => θ * l.frac + (1 - θ) * r.frac

def Leaf : Tree d → Type
  | leaf _ => Unit
  | node _ _ l r => Sum l.Leaf r.Leaf

def label : (t : Tree d) → t.Leaf → Bool
  | leaf b, _ => b
  | node _ _ l r, x => Sum.elim l.label r.label x

def avg : (t : Tree d) → (t.Leaf → ℝ) → ℝ
  | leaf _, u => u ()
  | node _ θ l r, u =>
      θ * l.avg (fun x => u (Sum.inl x)) + (1 - θ) * r.avg (fun x => u (Sum.inr x))

/-- Child means have the parent as barycentre. Each field jump is
parallel to the prescribed normal. -/
def Compatible : (t : Tree d) → X d m → (t.Leaf → X d m) → Prop
  | leaf _, F, u => u () = F
  | node n θ l r, F, u => ∃ a : Fin m → ℝ,
      l.Compatible (F + (1 - θ) • rankOne n a) (fun x => u (Sum.inl x)) ∧
      r.Compatible (F - θ • rankOne n a) (fun x => u (Sum.inr x))

end Tree

def treePower (t : Tree d) (L : Bool → X d m → ℝ) (F : X d m) : ℝ :=
  sInf {r | ∃ u : t.Leaf → X d m, t.Compatible F u ∧
    r = t.avg (fun x => L (t.label x) (u x))}

end Milton.Transport
