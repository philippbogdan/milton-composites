import Milton.P8.OrientedGeometry
import Milton.P8.Endpoints

/-! A full period filled with different cubical templates on disjoint
open patches has separated closed holes. All small holes lie strictly
inside their patch, even if the outer patches touch at a face. -/

namespace Milton.P8
open Milton.Elastic Set

theorem full_filling_geometry {d : ℕ} {ι : Type} [Fintype ι]
    {L : Lattice d} {q : ι → Patch L} {U : ι → Set (X d)} {c : Cell d}
    (hq : Pairwise fun i j => Disjoint (q i).region (q j).region)
    (hu : ∀ i, Cubical (U i)) (h : Filling (fullCell L) q U c) :
    insertGeometry c := by
  have he : c.lattice = L := h.lattice
  subst L
  apply Insertion.patterned_geometry hq hu
  rw [h.solid]
  ext x
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

end Milton.P8
