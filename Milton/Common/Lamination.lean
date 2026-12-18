import Milton.Common.LayerFamilies
import Milton.Common.Periodic.Slab
import Milton.Common.Periodic.Localize
import Milton.Common.Periodic.Cube

/-!
Common layer construction for the positive crystal and two-phase problems.
The three Fourier inputs are independent of the material parameters.
-/

noncomputable section
namespace Milton.Bounds
open Milton.Elastic Set

theorem layerDensity (d : ℕ) : LayerDensity d :=
  ⟨slabDensity d, localDensity d, fun _ hw ha => pairs_cube hw ha⟩

variable {d : ℕ}

theorem crystal_mixable {C S : Tensor d}
    (hc : IsCompact (pairs (crystal C S)))
    (hg : ∃ h, ∀ W, crystal C S W → Good W h)
    (hs : Stable (crystal C S)) :
    mixable (pairs (crystal C S)) :=
  (layerDensity d).crystal_mixable hc hg hs

theorem twoPhase_layer {κ₁ μ₁ κ₂ μ₂ f g t : ℝ}
    (hd : 0 < d) (hκ₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    {A B : Pair d}
    (hA : A ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f))
    (hB : B ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ g))
    {k : Frequency d} (hk : k ≠ 0) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ R ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ (t*f+(1-t)*g)), layerOK A B R k t :=
  (layerDensity d).twoPhase_layer hd hκ₁ hμ₁ hκ₂ hμ₂ hA hB hk ht

theorem twoPhase_mixable {κ₁ μ₁ κ₂ μ₂ : ℝ}
    (hd : 0 < d) (hκ₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    (f : ℝ) : mixable (pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f)) :=
  (layerDensity d).twoPhase_mixable hd hκ₁ hμ₁ hκ₂ hμ₂ f

end Milton.Bounds
