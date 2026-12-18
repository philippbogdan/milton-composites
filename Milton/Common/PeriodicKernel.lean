import Milton.Defs.Elastic

/-! Scalar periodic convolution on a physical period. -/
noncomputable section
namespace Milton.Elastic
open MeasureTheory

variable {d : ℕ}

def conv (L : Lattice d) (k f : X d → ℝ) (x : X d) :=
  ∫ z, k (x-z) * f z ∂periodMeasure L

end Milton.Elastic
