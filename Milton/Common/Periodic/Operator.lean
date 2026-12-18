import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! Whole-cell Hilbert spaces and bounded matrix multiplication. -/

noncomputable section
namespace Milton.Periodic

open MeasureTheory
open scoped InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Loads

variable [CompleteSpace E] [IsProbabilityMeasure μ]

def mean (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] : Lp E 2 μ →L[ℝ] E :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := Lp E 2 μ) (Lp.constL 2 μ ℝ)

theorem mean_inner (F : E) (z : Lp E 2 μ) :
    ⟪F, mean E μ z⟫_ℝ = ⟪Lp.constL 2 μ ℝ F, z⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ) (E := E) (F := Lp E 2 μ)
    (Lp.constL 2 μ ℝ) F z

end Loads

section Multiplication

variable {a : X → E →L[ℝ] E} {h : ℝ}
theorem mul_memLp (ha : AEStronglyMeasurable a μ) (hb : ∀ t, ‖a t‖ ≤ h)
    {z : X → E} (hz : MemLp z 2 μ) : MemLp (fun t => a t (z t)) 2 μ := by
  have hm : Continuous (fun x : (E →L[ℝ] E) × E => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  apply MemLp.of_le_mul (c := h) hz
    (hm.comp_aestronglyMeasurable (ha.prodMk hz.aestronglyMeasurable))
  filter_upwards with t
  exact ((a t).le_opNorm (z t)).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

/-- The multiplication operator is specified by a.e. evaluation, so no
particular choice of representatives for L² is used in the sequel. -/
theorem multiplier_exists (ha : AEStronglyMeasurable a μ) (hb : ∀ t, ‖a t‖ ≤ h) :
    ∃ A : Lp E 2 μ →L[ℝ] Lp E 2 μ, ∀ z, ⇑(A z) =ᵐ[μ] fun t => a t (z t) := by
  let op (z : Lp E 2 μ) := (mul_memLp ha hb (Lp.memLp z)).toLp (fun t => a t (z t))
  have he (z : Lp E 2 μ) : ⇑(op z) =ᵐ[μ] fun t => a t (z t) :=
    (mul_memLp ha hb (Lp.memLp z)).coeFn_toLp
  let B : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := op
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [he (x+y), Lp.coeFn_add x y, he x, he y, Lp.coeFn_add (op x) (op y)]
          with t h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₅, Pi.add_apply, h₃, h₄, map_add]
      map_smul' := by
        intro r x
        apply Lp.ext
        filter_upwards [he (r • x), Lp.coeFn_smul r x, he x, Lp.coeFn_smul r (op x)]
          with t h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, h₁, h₂, h₄, Pi.smul_apply, h₃, map_smul] }
  have hn : ∀ z, ‖B z‖ ≤ h * ‖z‖ := by
    intro z
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he z] with t ht
    change ‖op z t‖ ≤ h * ‖z t‖
    rw [ht]
    exact ((a t).le_opNorm (z t)).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
  exact ⟨B.mkContinuous h hn, he⟩

end Multiplication

end Milton.Periodic
