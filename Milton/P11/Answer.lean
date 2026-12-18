import Milton.P11.Interior
import Milton.P11.SectorBounds
import Milton.P11.Sheet
import Milton.P11.Testing

/-! The two complementary tests use the same periodic porous cell.
The only limiting process for the free dilation is over admissible
displacements in this cell. -/

noncomputable section
namespace Milton.P11
open Milton.Elastic

theorem interior_available : ∃ K f, InteriorData K f := by
  obtain ⟨C,f,hC,hs,hb,hv,ht⟩ := sector_smoothing
  obtain ⟨D,hD,he⟩ := sector_bounds
  refine ⟨C+D,f,by linarith,fun b h => hs b h.pos h.le,?_,?_,ht⟩
  · intro b h z hz
    have hu : BoundedAt C (f b) z := hb b h.pos h.le z hz
    exact hu.mono (by linarith)
  · intro b h e z hz hn
    have hu : CloseAt b C (f b) (sector z) z := by
      obtain ⟨h₁,h₂⟩ := hv b h.pos h.le z hz
      exact ⟨h₁,h₂⟩
    exact hu.trans (he b h e z hz hn)

theorem answer : Answer := by
  obtain ⟨_,_,hf⟩ := interior_available
  obtain ⟨_,_,p,hp⟩ := stiff_ready hf
  obtain ⟨c,hc,hfree,hsafe⟩ := sheet_ready p
  exact answer_of_tri hc hfree (hp c hc.1 hsafe)

end Milton.P11
