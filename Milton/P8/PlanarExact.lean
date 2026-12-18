import Milton.P8.PlanarStrict
import Milton.P8.ExactPositive
import Milton.P8.Exteriors

/-! The positive case admits a prescribed lattice. The planar
single-cell statement in every rank additionally uses the layout
carrying a one-dimensional stress space. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic

variable {D T : Tensor 2} {f : ℝ}

theorem planar_positive_exact (hD : pd D) (ht : pd T) (hf : 0 < f) (hf1 : f < 1)
    (hs : strictBound .void D f T) (L : Lattice 2) :
    ∃ c : Cell 2, c.lattice = L ∧ insertGeometry c ∧ c.frac = f ∧ response c .void D T :=
  Tune.exact_positive (Or.inl rfl) hD ht hf hf1 hs (planar_void_source hD) (moving .void hD) L

theorem planar_void_exteriors (hline : P9.PlaneLine)
    (R : Submodule ℝ (V 2)) : ExteriorAvailable .void R := by
  by_cases hb : R = ⊥
  · rw [hb]
    exact exterior_bot (Or.inl rfl) .void
  by_cases ht : R = ⊤
  · rw [ht]
    exact top_exterior .void
  exact P9.exterior_plane_of_bars P9.planeDiagonal hline
    (fun _ h => h.exterior (Or.inl rfl)) R hb ht

theorem planar_strict (hline : P9.PlaneLine) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    strictConclusion .void D f :=
  strict_of_exteriors (Or.inl rfl) hD (planar_void_source hD)
    (moving .void hD) (planar_void_exteriors hline) hf hf1

theorem planar_theorem81 (hline : P9.PlaneLine) (hD : pd D) :
    endpoints .void D ∧ ∀ f : ℝ, 0 < f → f < 1 →
      tensorTest .void D f ∧ (∀ T, test .void D f T ↔ bound .void D f T) ∧
      IsCompact (exactClosure .void D f) ∧ Convex ℝ (exactClosure .void D f) ∧
      layerConclusion .void D f ∧ strictConclusion .void D f := by
  refine ⟨(planar_answer .void hD).1,?_⟩
  intro f hf hf1
  have ht := (planar_answer .void hD).2 f hf hf1
  exact ⟨ht,test_iff_bound .void D hf hf1,exactClosure_compact .void hD f,
    exactClosure_convex ht.1,layerConclusion_of_release localTests (planar_void_short_joint hD)
      (Or.inl rfl) hD hf hf1,planar_strict hline hD hf hf1⟩

end Milton.P8
