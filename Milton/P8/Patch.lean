import Milton.P8.LocalTests

/-!
Physical cubes inside one period. Cubes are open and axis-aligned in
physical coordinates. Their closures lie strictly inside the period.
Adjacent cubes may share a face.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ}

def closedCube (d : ℕ) : Set (X d) := Icc 0 (fun _ => 1)

def openPeriod (L : Lattice d) : Set (X d) := L '' openCube d

def wrap (L : Lattice d) (x : X d) : X d :=
  L (fun i => Int.fract (L.symm x i))

structure Patch (L : Lattice d) where
  base : X d
  side : ℝ
  side_pos : 0 < side
  inside : ∀ x ∈ closedCube d, base + side • x ∈ openPeriod L

namespace Patch

variable {L : Lattice d} (q : Patch L)

def place (x : X d) : X d := q.base + q.side • x

def coord (x : X d) : X d := q.side⁻¹ • (x - q.base)

def region : Set (X d) := q.place '' openCube d

def share : ℝ := (periodMeasure L).real q.region

def holes (U : Set (X d)) : Set (X d) :=
  {x | wrap L x ∈ q.region ∧ q.coord (wrap L x) ∈ U}

@[simp] theorem coord_place (x : X d) : q.coord (q.place x) = x := by
  simp [coord, place, inv_smul_smul₀ q.side_pos.ne']

@[simp] theorem place_coord (x : X d) : q.place (q.coord x) = x := by
  simp [coord, place, smul_inv_smul₀ q.side_pos.ne']

end Patch

end Milton.P8
