import Milton.Targets.P6Ideal
import Milton.Defs.P6Cell

namespace Milton.P6

/-- At the fraction in the construction, actual periodic cells must
approach that same law simultaneously over all loads and contrasts. -/
def Answer : Prop := Ideal ∧ Realizes six

end Milton.P6
