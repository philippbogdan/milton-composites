import Milton.P7.Inner
import Milton.P7.Paths

/-!
The physical witness, with no premise on the existence of a shape or a
solution of a continuous obstacle problem. The two Hessians have been built
on the same fixed periodic geometry.
-/

noncomputable section
namespace Milton.P7

open Set MeasureTheory

theorem witness :
    ∃ s O U V, Inclusion s ∧ MeasurableSet O ∧ Contacts s O U V := by
  obtain ⟨B, U, h⟩ := outer_witness
  obtain ⟨P⟩ := packing_nonempty h.op h.subset_square h.nonempty
  obtain ⟨u⟩ := P.solution_nonempty h.op h.subset_square
  obtain ⟨V, harea, contacts⟩ := P.contact_fields u h
  refine ⟨projected '' P.shell u, projected '' B, U, V, ?_,
    (projected_open _ h.op).measurableSet, contacts⟩
  have hopen := P.shell_open u h.op h.subset_square
  have hK := P.cavity_regular u h.op h.subset_square
  have hd := P.cavity_disjoint u h.op h.subset_square
  have hl := P.cavity_finite u h.op h.subset_square
  have hn : (P.shell u).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, measureReal_empty] at harea
    norm_num at harea
  have hpath := shell_path_connected h.op h.convex h.bounded hK hd hl hopen hn
  exact ⟨B, P.cavity u, P.shell u, h.op, h.convex, h.area, fun _ hx => h.inside hx, hK, hd,
    hl, rfl, hopen, hpath, rfl, (projected_open _ hopen).measurableSet, harea⟩

end Milton.P7
