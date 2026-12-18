import Milton.P8.Gluing
import Milton.P8.Endpoints
import Milton.P8.Dual

/-! Repeating a single insert in a family of disjoint patches in an
arbitrary cell. These equations retain the exact total patch share. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set
open scoped InnerProductSpace

variable {d : ℕ} {ι : Type} [Fintype ι] {p : Phase} {D A : Tensor d}
  {c c' : Cell d} {q : ι → Patch c.lattice} {U : Set (X d)}
  {F H : V d} {y z : Field d}

theorem Filling.const_frac (h : Filling c q (fun _ => U) c') :
    c'.frac = c.frac - (∑ i, (q i).share) * (1 - cubeFrac U) := by
  rw [h.frac, Finset.sum_mul]

theorem Filling.const_primal (h : Filling c q (fun _ => U) c')
    (hA : response c' p D A) (hz : localTest p F z) :
    quad A F ≤ (c.frac - (∑ i, (q i).share)) * quad D F +
      (∑ i, (q i).share) * cubeCost U D z := by
  obtain ⟨z',hz',he,_⟩ := h.glue D (A := fun _ => F) (t := fun _ => z)
    (primal_const c p F) (fun _ => Eventually.of_forall fun _ _ => rfl) (fun _ => hz)
  rw [energy_const, ← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul] at he
  exact (hA.2 F).1 ⟨_,hz',he.symm⟩

theorem Filling.const_dual (h : Filling c q (fun _ => U) c') (D : Tensor d)
    (hy : dual c p H y) (hc : ∀ i, ∀ᵐ x ∂c.avg, x ∈ (q i).region → y x = H)
    (hz : localTest p.other H z) (hs : ∀ᵐ x ∂volume, x ∈ U → z x = 0) :
    ∃ y', dual c' p H y' ∧ energy c' D y' =
      energy c D y - (∑ i, (q i).share) * quad D H +
      (∑ i, (q i).share) * cubeCost U D z := by
  obtain ⟨y',hy',he,hs'⟩ := h.glue D (A := fun _ => H) (t := fun _ => z)
    hy.1 hc (fun _ => hz)
  rw [← Finset.sum_mul, ← Finset.sum_mul] at he
  exact ⟨_,⟨hy',hs' hy.2 (fun _ => hs)⟩,he⟩

end Milton.P8
