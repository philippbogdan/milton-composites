import Milton.P9.Bars

/-! Preserve prescribed lattice and core data through insertion of joints. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

def cubic (L : Lattice d) (_ : Set (X d)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x, L x = r • x

def BarsOn (R : Submodule ℝ (V d)) (shape : Lattice d → Set (X d) → Prop) : Prop :=
  ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ tsupport p ⊆ Ioo (-1:ℝ) 1 ∧
    (∫ s, p s) = 1 ∧ (∫ s, s * p s) = 0 ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (ι : Type) (_ : Fintype ι) (c : Cell d) (K : Set (X d)) (a : X d) (q : ι → Bar d),
      BarFrame R p B δ c K a q ∧ shape c.lattice K

theorem BarsOn.available {R : Submodule ℝ (V d)}
    {shape : Lattice d → Set (X d) → Prop} (h : BarsOn R shape) : BarsAvailable R := by
  obtain ⟨p,hp,ht,hm,hz,B,hB,h⟩ := h
  refine ⟨p,hp,ht,hm,hz,B,hB,fun δ hδ => ?_⟩
  obtain ⟨ι,inst,c,K,a,q,hf,_⟩ := h δ hδ
  exact ⟨ι,inst,c,K,a,q,hf⟩

theorem BarsAvailable.on_any {R : Submodule ℝ (V d)} (h : BarsAvailable R) :
    BarsOn R (fun _ _ => True) := by
  obtain ⟨p,hp,ht,hm,hz,B,hB,h⟩ := h
  refine ⟨p,hp,ht,hm,hz,B,hB,fun δ hδ => ?_⟩
  obtain ⟨ι,inst,c,K,a,q,hf⟩ := h δ hδ
  exact ⟨ι,inst,c,K,a,q,hf,trivial⟩

end Milton.P9
