import Milton.Defs.P8

/-!
Interface between the rim construction and cube insertion.
A local correction is smooth on physical space, with compact support
strictly inside the open cube. No scaling or insertion is implicit.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {d : ℕ}

/-- Open unit cube. Coordinate inequalities are componentwise. -/
def openCube (d : ℕ) : Set (X d) :=
  Set.pi Set.univ fun _ => Ioo (0 : ℝ) 1

/-- Strain and stress tests on the entire ambient space. -/
def localTest (p : Phase) (F : V d) (z : Field d) : Prop :=
  (∫ x in openCube d, z x) = F ∧
  match p with
  | .void => ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ tsupport w ⊆ openCube d ∧
      ∀ x, z x = F + sym (fun i j => fderiv ℝ w x (Pi.single j 1) i)
  | .rigid => ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ openCube d ∧
      (∀ x i, ∑ j, fderiv ℝ (fun x => (τ x).val (i,j)) x (Pi.single j 1) = 0) ∧
      ∀ x, z x = F + τ x

def cubeCost (U : Set (X d)) (D : Tensor d) (z : Field d) : ℝ :=
  ∫ x in openCube d \ U, quad D (z x)

def cubeFrac (U : Set (X d)) : ℝ :=
  volume.real (openCube d \ U)

/-- A finite-list consequence of the rim construction needed for cube insertion.
U is the retained extreme phase. No regularity is required of the starting
fields beyond that in the cell problem. The holes can be trimmed after
applying this lemma. -/
def LocalTests : Prop :=
  ∀ d : ℕ, dimOK d → ∀ (p : Phase) (D : Tensor d), pd D →
  ∀ c : Cell d, c.avg (frontier c.solid) = 0 →
  ∀ (n m : ℕ) (F : Fin n → V d) (z : Fin n → Field d)
    (H : Fin m → V d) (y : Fin m → Field d),
    (∀ i, primal c p (F i) (z i)) → (∀ j, dual c p (H j) (y j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ U : Set (X d), U ⊆ openCube d ∧ NullMeasurableSet U volume ∧
      volume (frontier U) = 0 ∧ |cubeFrac U - c.frac| ≤ ε ∧
      (∀ i, ∃ z' : Field d, localTest p (F i) z' ∧
        cubeCost U D z' ≤ energy c D (z i) + ε) ∧
      ∀ j, ∃ y' : Field d, localTest p.other (H j) y' ∧
        (∀ᵐ x ∂volume, x ∈ U → y' x = 0) ∧
        cubeCost U D.inverse y' ≤ energy c D.inverse (y j) + ε

end Milton.P8
