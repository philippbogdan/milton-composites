import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth compact cutoffs on a finite-dimensional real normed space. -/

noncomputable section
namespace Milton
open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem smooth_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, ζ =ᶠ[𝓝 x] (fun _ => 1) := by
  let P (S : Set E) := ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ S, ζ =ᶠ[𝓝 x] (fun _ => 1)
  apply hK.induction_on (p := P)
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport], by simp, by simp, by simp⟩
  · rintro s t hst ⟨f,hf,hfc,hfu,hfi,hft⟩
    exact ⟨f,hf,hfc,hfu,hfi,fun x hx => hft x (hst hx)⟩
  · rintro s t ⟨f,hf,hfc,hfu,hfi,hfs⟩ ⟨g,hg,hgc,hgu,hgi,hgt⟩
    refine ⟨fun x => f x + g x - f x * g x, (hf.add hg).sub (hf.mul hg),
      (hfc.add hgc).sub hfc.mul_right, ?_, ?_, ?_⟩
    · exact (tsupport_sub _ _).trans (union_subset
        ((tsupport_add f g).trans (union_subset hfu hgu))
        (tsupport_mul_subset_left.trans hfu))
    · intro x
      obtain ⟨hf₀,hf₁⟩ := hfi x
      obtain ⟨hg₀,hg₁⟩ := hgi x
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hf₁) hg₀]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr hg₁)]
    · rintro x (hx | hx)
      · filter_upwards [hfs x hx] with y hy
        simp [hy]
      · filter_upwards [hgt x hx] with y hy
        simp [hy]
  · intro x hx
    obtain ⟨f,hfu,hfc,hf,_,hfx⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds (hKU hx))
    let g := fun z => Real.smoothTransition (2 * f z)
    have hsup : Function.support g ⊆ Function.support f := by
      intro z hz he
      apply hz
      exact Real.smoothTransition.zero_of_nonpos (by simp [he])
    have ho : IsOpen {z | 1 < 2 * f z} := isOpen_lt continuous_const
      (continuous_const.mul hf.continuous)
    refine ⟨{z | 1 < 2 * f z}, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ?_),
      g, Real.smoothTransition.contDiff.comp (contDiff_const.mul hf),
      hfc.mono hsup, (closure_mono hsup).trans hfu, ?_, ?_⟩
    · change (1 : ℝ) < 2 * f x
      norm_num [hfx]
    · exact fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · intro y hy
      filter_upwards [ho.mem_nhds hy] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
end Milton
