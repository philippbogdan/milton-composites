import Milton.P4.Polynomial
import Milton.P4.Spectrum

/-!
# Polynomial agreement to a prescribed order

All polynomials here are functions of a parameter and three space
variables. Working modulo terms of a given order keeps the matrix
formulas independent of monomial enumeration.
-/

noncomputable section
namespace Milton.P4.Patch

abbrev MatrixPoly := ℝ → Vec → Mat

/-- The polynomial on the right approximates the one on the left.
Both are polynomial, with an explicit bound on the order of the error. -/
structure Agree (n : ℕ) (f g : Poly) : Prop where
  base : Vanish 0 g
  error : Vanish n (fun δ z => f δ z - g δ z)

def AgreeMat (n : ℕ) (A B : MatrixPoly) : Prop :=
  ∀ i j, Agree n (fun δ z => A δ z i j) (fun δ z => B δ z i j)

variable {n m k l : ℕ} {f f' g g' : Poly} {A B C : MatrixPoly}

namespace Agree

theorem poly (h : Agree n f g) : Vanish 0 f := by
  convert (h.error.lower (Nat.zero_le _)).add h.base using 1
  funext δ z
  ring

theorem refl (h : Vanish m f) (n : ℕ) : Agree n f f :=
  ⟨h.lower (Nat.zero_le _),by simpa only [sub_self] using Vanish.zero n⟩

theorem const (a : ℝ) (n : ℕ) : Agree n (fun _ _ => a) (fun _ _ => a) :=
  refl (Vanish.const _) n

theorem lower (h : Agree n f g) (h' : m ≤ n) : Agree m f g :=
  ⟨h.base,h.error.lower h'⟩

theorem trans (h : Agree n f g) (h' : Agree n g g') : Agree n f g' := by
  refine ⟨h'.base,?_⟩
  convert h.error.add h'.error using 1
  funext δ z
  ring

theorem neg (h : Agree n f g) :
    Agree n (fun δ z => -f δ z) (fun δ z => -g δ z) := by
  refine ⟨h.base.neg,?_⟩
  convert h.error.neg using 1
  funext δ z
  ring

theorem add (h : Agree n f g) (h' : Agree n f' g') :
    Agree n (fun δ z => f δ z + f' δ z) (fun δ z => g δ z + g' δ z) := by
  refine ⟨h.base.add h'.base,?_⟩
  convert h.error.add h'.error using 1
  funext δ z
  ring

theorem sub (h : Agree n f g) (h' : Agree n f' g') :
    Agree n (fun δ z => f δ z - f' δ z) (fun δ z => g δ z - g' δ z) := by
  refine ⟨h.base.sub h'.base,?_⟩
  convert h.error.sub h'.error using 1
  funext δ z
  ring

theorem mul_of_order (h : Agree n f g) (h' : Agree m f' g') (h₁ : Vanish k g)
    (h₂ : Vanish l g') (h₃ : k ≤ n) {r : ℕ} (hr : r ≤ n+l) (hr' : r ≤ m+k) :
    Agree r (fun δ z => f δ z * f' δ z) (fun δ z => g δ z * g' δ z) := by
  have ha : Vanish k f := by
    convert (h.error.lower h₃).add h₁ using 1
    funext δ z
    ring
  refine ⟨h.base.mul h'.base,?_⟩
  convert ((h.error.mul h₂).lower hr).add ((h'.error.mul ha).lower hr') using 1
  funext δ z
  ring

theorem mul (h : Agree n f g) (h' : Agree n f' g') :
    Agree n (fun δ z => f δ z * f' δ z) (fun δ z => g δ z * g' δ z) :=
  h.mul_of_order h' h.base h'.base (Nat.zero_le _) le_rfl le_rfl

theorem times (h : Agree n f g) (hp : Vanish m f') :
    Agree (n+m) (fun δ z => f δ z * f' δ z) (fun δ z => g δ z * f' δ z) :=
  h.mul_of_order (refl hp (n+m)) h.base hp (Nat.zero_le _) le_rfl le_rfl

theorem vanish (h : Agree n f g) (hg : Vanish n g) : Vanish n f := by
  convert h.error.add hg using 1
  funext δ z
  ring

end Agree

namespace AgreeMat

theorem lower (h : AgreeMat n A B) (h' : m ≤ n) : AgreeMat m A B :=
  fun i j => (h i j).lower h'

theorem sub (h : AgreeMat n A B) {D : MatrixPoly} (h' : AgreeMat n C D) :
    AgreeMat n (fun δ z => A δ z - C δ z) (fun δ z => B δ z - D δ z) :=
  fun i j => (h i j).sub (h' i j)

private theorem adj_entry (M : Mat) (i j : Fin 3) :
    M.adjugate i j =
      M (j+1) (i+1) * M (j+2) (i+2) - M (j+2) (i+1) * M (j+1) (i+2) := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.reduceFinMk] <;> ring

theorem adj (h : AgreeMat n A B) :
    AgreeMat n (fun δ z => (A δ z).adjugate) (fun δ z => (B δ z).adjugate) := by
  intro i j
  simp only [adj_entry]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

theorem stress_agree (h : AgreeMat n A B) (hp : Vanish m f) :
    AgreeMat n (fun δ z => stress (f δ z) (A δ z))
      (fun δ z => stress (f δ z) (B δ z)) := by
  have h₁ : AgreeMat n (fun _ _ => 1) (fun _ _ => 1) := fun _ _ => Agree.const _ n
  intro i j
  exact ((Agree.refl hp n).mul (h₁ i j)).sub ((h.sub h₁).adj i j)

theorem det (h : AgreeMat n A B) :
    Agree n (fun δ z => (A δ z).det) (fun δ z => (B δ z).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply Agree.add | apply Agree.neg | apply Agree.mul

end AgreeMat
end Milton.P4.Patch
