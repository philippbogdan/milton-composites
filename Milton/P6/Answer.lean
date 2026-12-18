import Milton.Targets.P6
import Milton.P6.Ideal
import Milton.P6.Material

namespace Milton.P6

theorem realizes_six : Realizes six := realizes six valid_six

/-- A quarter-volume periodic sequence attains the new isotropic law. -/
theorem answer : Answer := ⟨ideal, realizes_six⟩

end Milton.P6
