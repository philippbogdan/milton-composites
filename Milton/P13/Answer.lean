import Milton.P13.Reduction
import Milton.Common.Lamination

/-! The isotropic shear interval at every bulk in Hill's closed interval. -/
namespace Milton.P13

theorem answer : Answer := answer_of_density (Milton.Bounds.layerDensity 3)

end Milton.P13
