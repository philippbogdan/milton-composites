import Milton.Defs.Elastic

/-! The physical phase at an integral frequency in reciprocal lattice coordinates. -/

noncomputable section
namespace Milton.Elastic

def wave {d : ℕ} (L : Lattice d) (k : Fin d → ℤ) (x : X d) : ℝ :=
  2 * Real.pi * ∑ i, (k i : ℝ) * L.symm x i

def waveVector {d : ℕ} (L : Lattice d) (k : Fin d → ℤ) : X d :=
  fun j => ∑ i, (k i : ℝ) * L.symm (Pi.single j 1) i

end Milton.Elastic
