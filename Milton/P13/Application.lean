import Milton.Common.Sharp
import Milton.Common.Periodic.Effective
import Milton.P13.Hill
import Milton.P13.Crystal

/-!
Hill exclusion and attainment in the positive-crystal class. Both signs
use the same material. The only remaining common inputs in this file
are the layer construction and the comparison with cube trials.
-/

noncomputable section
namespace Milton.P13

open Milton.Elastic Milton.Bounds Milton.P8 Set MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {C S : Tensor d}

theorem crystal_realizes (hp : inverses C S) : realizesAll (crystal C S) :=
  realizesAll_of_good (fun _ hW => crystal_good hp hW)

theorem crystal_contains (hp : inverses C S) : (C,S) ∈ pairs (crystal C S) := by
  refine pairs_constant (p := (C,S)) (crystal_realizes hp) hp ?_
  refine ⟨fun _ => 1,fun _ => ?_,fun _ _ => aestronglyMeasurable_const,?_⟩
  · simp [rotation]
  · funext σ x F
    rw [pullback_one]
    cases σ <;> rfl

theorem crystal_compact (hp : inverses C S) :
    IsCompact (pairs (crystal C S)) ∧ ∀ p ∈ pairs (crystal C S), inverses p.1 p.2 := by
  let h := max 1 (max ‖C‖ ‖S‖)
  have hb : ∀ p K W, crystal C S W → effective K W p → Bracket h p :=
    fun _ _ _ hW he => effective_bracket (crystal_good hp hW) he
  exact ⟨compact_pairs h (le_max_left ..) hb, inverses_of_mem h (le_max_left ..) hb⟩

/-- The direct and complementary Hill tests apply to all tensor limits. -/
theorem hydro_le_crystal {p : Pair d} (hp : p ∈ pairs (crystal C S)) (σ : Sign) :
    bulkRead σ p ≤ bulkRead σ (C,S) := by
  have hc := isClosed_le (continuous_bulkRead (d := d) σ)
    (continuous_const (y := bulkRead σ (C,S)))
  refine closure_minimal ?_ hc hp
  rintro u ⟨K,W,⟨R,hR,_,rfl⟩,he⟩
  apply he.uniform_bound σ (hydro d)
  intro x
  rw [(hR x).hydro_pullback]
  cases σ <;> rfl

section Three
variable {C S : Tensor 3}

theorem hill_bounds (hp : inverses C S) {K M : ℝ} (h : admitted (crystal C S) K M) :
    K ∈ Icc ((quad S (hydro 3))⁻¹ / 3) (quad C (hydro 3) / 3) := by
  obtain ⟨p,hp₀,hiso⟩ := h
  have hi := (crystal_compact hp).2 p hp₀
  have hpos := (isotropic_positive (.inr rfl) hi.1 hiso).1
  have hS := hp.2.1.2 _ (hydro_ne (by decide))
  have hl := hydro_le_crystal hp₀ .minus
  have hu := hydro_le_crystal hp₀ .plus
  rw [isotropic_bulkRead (by decide) hi hiso] at hl hu
  have hr := (inv_le_comm₀ hpos hS).mp hl
  change (↑(3:ℕ):ℝ)*K ≤ quad C (hydro 3) at hu
  norm_num at hr hu
  rw [mem_Icc, div_le_iff₀ (by norm_num : (0:ℝ) < 3), le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  constructor <;> linarith

/-- A witness for each bulk extreme, with no assumption that they differ. -/
theorem hill_endpoints (hp : inverses C S) (hm : mixable (pairs (crystal C S))) :
    (∃ M, admitted (crystal C S) ((quad S (hydro 3))⁻¹ / 3) M) ∧
    (∃ M, admitted (crystal C S) (quad C (hydro 3) / 3) M) := by
  obtain ⟨hc,hi⟩ := crystal_compact hp
  have hr := rotationStable_crystal C S
  have h₀ := crystal_contains hp
  constructor
  · obtain ⟨u,hu,he⟩ := hill_eigen hc hi hr hm h₀ .minus
    change u.2 (hydro 3) = quad S (hydro 3) • hydro 3 at he
    have hS := hp.2.1.2 _ (hydro_ne (by decide))
    have hh := (hi u hu).symm.eigen he hS
    apply isotropicOfHydro (.inr rfl) hc hi hr hm hu
    norm_num
    rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  · obtain ⟨u,hu,he⟩ := hill_eigen hc hi hr hm h₀ .plus
    change u.1 (hydro 3) = quad C (hydro 3) • hydro 3 at he
    apply isotropicOfHydro (.inr rfl) hc hi hr hm hu
    norm_num
    rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem sharp_crystal (hp : inverses C S)
    (hm : mixable (pairs (crystal C S)))
    (hs : ∀ B ε η r, 0 ≤ r →
      lowerBounds (costs (crystal C S) B ε η r) =
        lowerBounds (reading B ε η r '' pairs (crystal C S))) :
    sharp (crystal C S) ((quad S (hydro 3))⁻¹ / 3) (quad C (hydro 3) / 3) := by
  obtain ⟨hc,hi⟩ := crystal_compact hp
  obtain ⟨hl,hu⟩ := hill_endpoints hp hm
  exact sharp_of (.inr rfl) (crystal C S) (crystal_realizes hp) hc hi
    (rotationStable_crystal C S) hm hs (fun _ _ => hill_bounds hp) hl hu

end Three
end Milton.P13
