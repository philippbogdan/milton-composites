import Milton.P8.PorousExteriors
import Milton.P9.PlanarFrame

/-! Exact tensor closure and realization at prescribed volume. -/

namespace Milton.P8

theorem porousExteriors : PorousExteriors :=
  porousExteriors_of_line P9.planeLine

theorem theorem81 : Theorem81 :=
  theorem81_of_line P9.planeLine

end Milton.P8
