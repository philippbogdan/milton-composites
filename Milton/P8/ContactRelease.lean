import Milton.P8.Contact
import Milton.P8.DualExists

/-!
A rigid framework survives every filling of its elastic exterior. Its
constraint on dual strains forces the complementary kernel of compliance
even for a singular cell response.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {R : Submodule ℝ (V d)} {ε : ℝ} {c c' : Cell d}
  {U : Set (X d)} {e : V d} {D A : Tensor d}

theorem weakGradient_change_solid (hL : c'.lattice = c.lattice)
    {w : X d → X d} {G : X d → Array₂ d} (hw : weakGradient c' w G) :
    weakGradient c w G := by
  simpa only [weakGradient, Cell.avg, hL] using hw

theorem dual_rigid_mono (hL : c'.lattice = c.lattice)
    (hs : ∀ᵐ x ∂c.avg, x ∈ c'.solid → x ∈ c.solid)
    {H : V d} {y : Field d} (hy : dual c' .rigid H y) :
    dual c .rigid H y := by
  have hm : c'.avg = c.avg := by simp only [Cell.avg, hL]
  refine ⟨?_,?_⟩
  · simpa only [primal, Phase.other, strain, weakGradient, atMean, hm, hL] using hy.1
  · have hy' := hy.2
    rw [hm] at hy'
    filter_upwards [hs,hy'] with x hs' hx using fun h => hx (mt hs' h)

theorem Contact.range (h : Contact R ε c U) (hL : c'.lattice = c.lattice)
    (hs : ∀ᵐ x ∂c.avg, x ∈ c'.solid → x ∈ c.solid)
    (hD : pd D) (hA : response c' .rigid D A) (F : V d) : A F ∈ R := by
  obtain ⟨y,hy,_⟩ := dual_exists hD hA F
  exact h.forced _ _ (dual_rigid_mono hL hs hy)

theorem Contact.annihilates (h : Contact R ε c U) (hL : c'.lattice = c.lattice)
    (hs : ∀ᵐ x ∂c.avg, x ∈ c'.solid → x ∈ c.solid)
    (hD : pd D) (hA : response c' .rigid D A) (he : e ∈ Rᗮ) : A e = 0 := by
  apply ext_inner_left ℝ
  intro F
  rw [hA.1 F e, inner_zero_right]
  exact (R.mem_orthogonal e).mp he _ (h.range hL hs hD hA F)

end Milton.P8
