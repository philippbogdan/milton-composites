import Milton.Targets.P13
import Milton.Common.LayerFamilies
import Milton.Common.Costs
import Milton.P13.Application

/-! The three common approximation statements suffice for every
positive crystal. They are discharged in the answer module. -/
namespace Milton.P13
open Milton.Elastic Milton.Bounds Milton.P8

theorem answer_of_density (hd : LayerDensity 3) : Answer := by
  intro C hC
  let S := C.inverse
  have hp : inverses C S :=
    ⟨hC, inverse_pd hC, fun F => ⟨inverse_apply hC F, apply_inverse hC F⟩⟩
  refine ⟨S,hp,?_⟩
  obtain ⟨hg,hs⟩ := crystal_good_stable hp
  have hc := (crystal_compact hp).1
  have hm := hd.crystal_mixable hc hg hs
  obtain ⟨_,hw⟩ := hg
  exact sharp_crystal hp hm (lowerBounds_costs_of_cube hw (hd.cube _ ⟨_,hw⟩ hs))

end Milton.P13
