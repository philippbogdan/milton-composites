import Milton.P8.RigidLine
import Milton.Common.PlanarSpaces

/-! The proper nonzero strain spaces in dimension two are lines or planes. -/
noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Milton.P8.Rigid.Algebra

theorem readings_two (R : Submodule ℝ (V 2)) (hb : R ≠ ⊥) (ht : R ≠ ⊤) :
    Readings R := by
  rcases plane_line_or_perp R hb ht with ⟨e,he⟩ | ⟨e,he,hR⟩
  · rw [he]
    exact readings_line e
  · rw [hR]
    exact readings_hyperplane he

end Milton.P8.Rigid
