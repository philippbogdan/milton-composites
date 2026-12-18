import Milton.P8.Patch

/-! The geometry left after trimming the extreme phase inside a unit cube. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set

variable {d : ℕ}

def standardLattice (d : ℕ) : Lattice d := ContinuousLinearEquiv.refl ℝ (X d)

def closedPatch {L : Lattice d} (q : Patch L) : Set (X d) :=
  q.place '' closedCube d

/-- A finite union of pairwise disjoint closed cubes, each lying strictly
inside the open unit cube. Disjoint compact sets have positive separation. -/
def Cubical (U : Set (X d)) : Prop :=
  ∃ (n : ℕ) (q : Fin n → Patch (standardLattice d)),
    U = ⋃ i, closedPatch (q i) ∧
    Pairwise (fun i j => Disjoint (closedPatch (q i)) (closedPatch (q j)))

end Milton.P8
