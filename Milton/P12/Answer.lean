import Milton.Targets.P12
import Milton.P12.Stack

namespace Milton.P12

/-- Sharp energy bound for both specified experiments on the reference square. -/
theorem answer : Answer := by
  refine ⟨stack_layout, fun ℓ J γ hJ _ => ⟨?_, minimum_stack ℓ hJ γ⟩⟩
  exact fun _ hS _ hr => lower ℓ hJ hS hr

end Milton.P12
