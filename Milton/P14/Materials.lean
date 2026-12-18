import Milton.P14.Hill
import Milton.P14.Extremes
import Milton.P14.Recovery
import Milton.Common.Costs
import Milton.Common.Sharp

/-!
The complete joint section at all finite positive phase moduli. The slope
can be arbitrarily large. Both extremal shears and every intervening one
have a common-cell recovery sequence at each allowed bulk.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Set

theorem finite : Finite := by
  intro d hd κ₁ μ₁ κ₂ μ₂ f hk₁ hμ₁ hk₂ hμ₂ hf
  have hd₀ : 0 < d := by omega
  obtain ⟨hg,hs⟩ := twoPhase_good_stable hd₀ hk₁ hμ₁ hk₂ hμ₂ f
  obtain ⟨hc,hi,hall⟩ := bounds_of_good hg
  have hcube := (layerDensity d).cube _ hg hs
  obtain ⟨_,hw⟩ := hg
  obtain ⟨hl,hu⟩ := extreme_bulks hd hf hk₁ hμ₁ hk₂ hμ₂
  exact sharp_of hd _ hall hc hi (rotationStable_twoPhase d κ₁ μ₁ κ₂ μ₂ f)
    (twoPhase_mixable hd₀ hk₁ hμ₁ hk₂ hμ₂ f) (lowerBounds_costs_of_cube hw hcube)
    (fun _ _ => admitted_bulk hd hf hk₁ hμ₁ hk₂ hμ₂) hl hu

theorem joint_recovery {d : ℕ} (hd : d = 2 ∨ d = 3) {κ₁ μ₁ κ₂ μ₂ f : ℝ}
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    (hf : f ∈ Icc (0 : ℝ) 1) (B : Loads d) :
    ∃ H : Sign → Sign → ℝ → ℝ,
      (∀ ε η r, 0 ≤ r →
        IsGLB (costs (twoPhase d κ₁ μ₁ κ₂ μ₂ f) B ε η r) (H ε η r)) ∧
      ∀ K ∈ Icc (shifted f κ₁ κ₂ (bulkShift d (min μ₁ μ₂)))
          (shifted f κ₁ κ₂ (bulkShift d (max μ₁ μ₂))),
        ∃ L : Sign → ℝ, (∀ η, 0 < L η ∧ IsLUB (cuts H η (d*K)) (L η)) ∧
          L .plus / 2 ≤ 1 / (2 * L .minus) ∧
          (∀ M, recovery d κ₁ μ₁ κ₂ μ₂ f K M ↔
            M ∈ Icc (L .plus / 2) (1 / (2 * L .minus))) ∧
          recovery d κ₁ μ₁ κ₂ μ₂ f K (L .plus / 2) ∧
          recovery d κ₁ μ₁ κ₂ μ₂ f K (1 / (2 * L .minus)) := by
  obtain ⟨_,_,_,_,_,h⟩ := finite d hd κ₁ μ₁ κ₂ μ₂ f hk₁ hμ₁ hk₂ hμ₂ hf
  obtain ⟨H,hH,hs⟩ := h B
  refine ⟨H,hH,fun K hK => ?_⟩
  obtain ⟨L,hL,hle,he⟩ := hs K hK
  have hr (M) := (admitted_iff_recovery hd hk₁ hμ₁ hk₂ hμ₂).symm.trans (he M)
  exact ⟨L,hL,hle,hr,(hr _).mpr ⟨le_rfl,hle⟩,(hr _).mpr ⟨hle,le_rfl⟩⟩

end Milton.P14
