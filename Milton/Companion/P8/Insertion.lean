import Milton.Defs.P8
import Milton.Companion.P8.Duality

/-! Problem 8, cube insertion. The physical unit cube can have
any orientation. One solid, fixed before the loads are quantified, serves
the entire primal and dual families. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ}

/-- The image of the open unit cube in physical coordinates. -/
def insertDomain (L : Lattice d) : Set (X d) :=
  L '' Set.pi univ (fun _ => Ioo (0 : ℝ) 1)

/-- Include all faces when specifying the physical rim. -/
def insertClosed (L : Lattice d) : Set (X d) :=
  L '' Icc (0 : X d) (fun _ => 1)

/-- A rotation or reflection in the physical Euclidean metric. -/
def unitOrientation (L : Lattice d) : Prop :=
  ∀ x : X d, ∑ i, (L x i)^2 = ∑ i, (x i)^2

/-- The entire extreme part in the closed cube consists of finitely many
closed cubes, strictly inside it. Pairwise disjoint compact sets have
positive separation. The family can be empty. -/
def insertGeometry (c : Cell d) : Prop :=
  ∃ (n : ℕ) (b : Fin n → X d) (s : Fin n → ℝ),
    let Q := fun i => (fun x => b i + s i • x) '' Icc (0 : X d) (fun _ => 1)
    (∀ i, 0 < s i ∧ Q i ⊆ insertDomain c.lattice) ∧
    Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
    ∀ x ∈ insertClosed c.lattice, x ∈ c.solid ↔ x ∉ ⋃ i, Q i

/-- The field equals its prescribed mean outside a compact core. For a
strain, the displacement there is the affine field with gradient F,
since its periodic correction is zero on this rim. -/
def insertTrial (c : Cell d) (p : Phase) (F : V d) (z : Field d) : Prop :=
  primal c p F z ∧
    ∃ K : Set (X d), IsCompact K ∧ K ⊆ insertDomain c.lattice ∧
      (∀ x ∈ insertClosed c.lattice, x ∉ K → z x = F) ∧
      (p = .void → ∃ (w : X d → X d) (G : X d → Array₂ d),
        weakGradient c w G ∧ (∀ᵐ x ∂c.avg, z x = F + sym (G x)) ∧
        ∀ x ∈ insertClosed c.lattice, x ∉ K → w x = 0)

/-- Either a regular actual cell, including singular responses, or a
positive definite tensor in the joint closure at the given fraction. -/
def insertSource (p : Phase) (D : Tensor d) (g : ℝ) (A : Tensor d) : Prop :=
  (∃ c : Cell d, c.avg (frontier c.solid) = 0 ∧ c.frac = g ∧ response c p D A) ∨
    (pd A ∧ A ∈ joint p D g)

/-- The dual test is required for every mean in the range of A, with
the partial inverse cost. Both error estimates are homogeneous. -/
def Lemma84 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (p : Phase) (D : Tensor d), pd D →
    ∀ (g : ℝ) (A : Tensor d), insertSource p D g A →
    ∀ (L : Lattice d), unitOrientation L → ∀ ε : ℝ, 0 < ε →
    ∃ (c : Cell d) (J : Tensor d), c.lattice = L ∧ insertGeometry c ∧
      |c.frac - g| ≤ ε ∧ partialInverse A J ∧
      (∀ F : V d, ∃ z, insertTrial c p F z ∧
        energy c D z ≤ quad A F + ε * ‖F‖^2) ∧
      ∀ H ∈ LinearMap.range A.toLinearMap, ∃ y, insertTrial c p.other H y ∧
        (∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0) ∧
        energy c D.inverse y ≤ quad J H + ε * ‖H‖^2

end Milton.P8
