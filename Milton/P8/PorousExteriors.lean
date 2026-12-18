import Milton.P9.Frame
import Milton.P8.PlanarExact
import Milton.P8.AssemblyExact
import Milton.P8.ExactStatement
import Milton.P8.Answer

/-! Simultaneous stress constraints on singular porous targets.
The spatial exterior is available at every rank. For the plane the
only extra input is a bar layout for one retained stress line. -/

namespace Milton.P8
open Milton.Elastic

theorem spatial_void_exteriors (R : Submodule ℝ (V 3)) : ExteriorAvailable .void R := by
  by_cases hb : R = ⊥
  · rw [hb]
    exact exterior_bot (Or.inr rfl) .void
  exact P9.exterior_spatial_of_bars (by decide) (P9.spatialBars (d := 3) (by decide))
    (fun _ h => P9.BarsAvailable.exterior (Or.inr rfl) h) R hb

theorem spatial_strict {D : Tensor 3} {f : ℝ} (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    strictConclusion .void D f := by
  have hj : StrictJoint .void D :=
    strict_joint localTests (shortJoint_of_lemma87 lemma87 (Or.inr rfl) .void hD)
      (Or.inr rfl) hD
  have hs : Tune.Source .void D := Tune.source_of_joint (Or.inr rfl) hD localTests
    (fun _ _ h h' ht hs => hj h h' ht hs)
  exact strict_of_exteriors (Or.inr rfl) hD hs (moving .void hD) spatial_void_exteriors hf hf1

theorem porousExteriors_of_line (hline : P9.PlaneLine) : PorousExteriors := by
  intro d hd R _ _
  rcases hd with rfl | rfl
  · exact planar_void_exteriors hline R
  · exact spatial_void_exteriors R

theorem theorem81_of_line (hline : P9.PlaneLine) : Theorem81 :=
  theorem81_of_exteriors (porousExteriors_of_line hline) rigidContact

theorem theorem89_of_line (hline : P9.PlaneLine) : Theorem89 :=
  theorem89_of_release localTests lemma87 (theorem81_of_line hline)

end Milton.P8
