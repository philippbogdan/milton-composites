import Milton.Common.Route
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Space for contacts away from a finite segment family

Each forbidden segment lies in a subspace of dimension at most two.
Their union is closed and has measure zero, leaving a nonempty open
region in any prescribed open chamber.
-/

noncomputable section
namespace Milton.P9.Spokes
open Milton.Elastic Set Filter Topology MeasureTheory
variable {d : ℕ} {U S : Set (X d)} {ι : Type} [Fintype ι]

theorem avoid (hd : 3 ≤ d) (hu : IsOpen U) (hn : U.Nonempty) (hs : SegmentFamily S) :
    ∃ V ⊆ (U \ S), IsOpen V ∧ V.Nonempty := by
  classical
  obtain ⟨n,a,b,rfl⟩ := hs
  let L (j : Fin n) := Submodule.span ℝ ({a j,b j} : Set (X d))
  have hL (j : Fin n) : L j ≠ ⊤ := by
    have hdim : Module.finrank ℝ (L j) ≤ 2 := by
      let s : Finset (X d) := {a j,b j}
      have he : Submodule.span ℝ (s : Set (X d)) = L j := by simp [s,L]
      rw [← he]
      refine (finrank_span_le_card (s : Set (X d))).trans ?_
      simpa [s] using Finset.card_insert_le (a j) ({b j} : Finset (X d))
    intro he
    rw [he,finrank_top] at hdim
    simp [X] at hdim
    omega
  let W := ⋃ j, (L j : Set (X d))
  have hc : IsClosed W := isClosed_iUnion_of_finite fun j =>
    (L j).isClosed_of_finiteDimensional
  have hz : volume W = 0 :=
    measure_iUnion_null fun j => Measure.addHaar_submodule volume (L j) (hL j)
  have hsub : (⋃ j, segment ℝ (a j) (b j)) ⊆ W := by
    apply iUnion_mono
    intro j x hx
    obtain ⟨u,v,_,_,_,rfl⟩ := hx
    exact (L j).add_mem ((L j).smul_mem u (Submodule.subset_span (by simp)))
      ((L j).smul_mem v (Submodule.subset_span (by simp)))
  have hne : ¬U ⊆ W := fun h => (hu.measure_pos volume hn).ne' (measure_mono_null h hz)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hne
  exact ⟨U \ W,fun _ hy => ⟨hy.1,fun he => hy.2 (hsub he)⟩, hu.sdiff hc, x,hx,hx'⟩

theorem distinct (hd : 3 ≤ d) (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ b : ι → X d, Function.Injective b ∧ ∀ i, b i ∈ U := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hi : U.Infinite := fun h => (hu.measure_pos volume hn).ne' (h.measure_zero volume)
  let f := hi.natEmbedding U
  let g := Fintype.equivFin ι
  refine ⟨fun i => (f (g i).val).val,?_,fun i => (f (g i).val).property⟩
  intro i j he
  exact g.injective (Fin.ext (f.injective (Subtype.ext he)))

theorem perturb {κ : Type} [Fintype κ] (hu : IsOpen U) {b : ι → X d}
    (hb : Function.Injective b) (hi : ∀ i, b i ∈ U) {v : κ → X d}
    (hv : Function.Injective v) :
    ∃ h : ℝ, 0 < h ∧ Function.Injective (fun j : ι × κ => b j.1 + h • v j.2) ∧
      ∀ j : ι × κ, b j.1 + h • v j.2 ∈ U := by
  let p (j : ι × κ) (h : ℝ) := b j.1 + h • v j.2
  have hc (j) : Continuous (p j) := continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j, p j h ∈ U := by
    refine eventually_all.mpr fun j => (hu.preimage (hc j)).mem_nhds ?_
    simpa [p] using hi j.1
  have hsep : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j k : ι × κ, j.1 ≠ k.1 → p j h ≠ p k h := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hj : j.1 = k.1
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have ht : ∀ᶠ h in 𝓝 (0:ℝ), p j h ≠ p k h :=
      (isOpen_ne_fun (hc j) (hc k)).mem_nhds (by simpa [p] using hb.ne hj)
    exact ht.mono fun _ ht _ => ht
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hpos,hmem,hdis⟩ := (hp.and ((he.and hsep).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h,hpos,?_,hmem⟩
  intro j k hjk
  have hj : j.1 = k.1 := Classical.byContradiction fun hne => hdis j k hne hjk
  apply Prod.ext hj
  dsimp only at hjk
  rw [hj] at hjk
  exact hv (smul_right_injective _ hpos.ne' (add_left_cancel hjk))

end Milton.P9.Spokes
