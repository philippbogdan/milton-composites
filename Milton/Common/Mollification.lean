import Milton.Common.TorusConvolution

/-!
Periodic smoothing on an arbitrary lattice. One sequence of smooth
kernels works for every scalar datum on the physical period. A compact
portion of an open periodic zero region remains a zero region.
-/
noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff
attribute [local instance] instMeasureSpaceUnitAddCircle

variable {d : ℕ}

namespace Mollify

theorem conv_eq_smoothen (L : Lattice d) (n : ℕ) (f : X d → ℝ) (x : X d) :
    conv L (physical L n) f x = smoothen n (f ∘ representative L) (reducePeriod L x) := by
  rw [conv, ← integral_representative]
  simp only [physical,Function.comp_apply,reducePeriod_sub,reducePeriod_representative,smoothen]

theorem conv_mean (L : Lattice d) (n : ℕ) {f : X d → ℝ}
    (hf : MemLp f 2 (periodMeasure L)) :
    (∫ x, conv L (physical L n) f x ∂periodMeasure L) = ∫ x, f x ∂periodMeasure L := by
  have ht := hf.comp_measurePreserving (representative_measurePreserving L)
  rw [← integral_representative, ← integral_representative L f]
  simp only [conv_eq_smoothen,reducePeriod_representative]
  exact smoothen_mean n (ht.integrable (by norm_num))

theorem conv_tendsto (L : Lattice d) {f : X d → ℝ}
    (hf : MemLp f 2 (periodMeasure L)) :
    Tendsto (fun n => ∫ x, (conv L (physical L n) f x - f x)^2 ∂periodMeasure L)
      atTop (𝓝 0) := by
  have ht := hf.comp_measurePreserving (representative_measurePreserving L)
  simp only [← integral_representative,conv_eq_smoothen,reducePeriod_representative]
  exact smoothen_tendsto ht

theorem conv_vanish (L : Lattice d) {f : X d → ℝ} (K U : Set (X d))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hp : periodic L (fun x => x ∈ U))
    (hf : ∀ᵐ x ∂periodMeasure L, x ∈ U → f x = 0) :
    ∀ᶠ n in atTop, ∀ x ∈ K, conv L (physical L n) f x = 0 := by
  let D := L '' Icc (0 : X d) (fun _ => (1:ℝ))
  have hD : IsCompact D := isCompact_Icc.image L.continuous
  have hae : ∀ᵐ z ∂periodMeasure L, z ∈ D := by
    apply (ae_map_iff L.continuous.measurable.aemeasurable (p := fun z => z ∈ D) hD.measurableSet).mpr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
    exact mem_image_of_mem L hz
  let B := (fun p : X d × X d => reducePeriod L (p.1-p.2)) '' (K ×ˢ (D \ U))
  have hB : IsCompact B := (hK.prod (hD.diff hU)).image
    ((continuous_reducePeriod L).comp (continuous_fst.sub continuous_snd))
  have hz : 0 ∉ B := by
    rintro ⟨⟨x,z⟩,⟨hx,-,hz⟩,he⟩
    change reducePeriod L (x-z) = 0 at he
    rw [reducePeriod_sub, sub_eq_zero] at he
    exact hz (Eq.mp (hp.eq_of_reducePeriod_eq he) (hKU hx))
  filter_upwards [kernel_vanish hB hz] with n hn x hx
  unfold conv
  apply integral_eq_zero_of_ae
  filter_upwards [hae,hf] with z hzD hfz
  change _ = (0 : ℝ)
  by_cases hu : z ∈ U
  · rw [hfz hu,mul_zero]
  · have he : reducePeriod L (x-z) ∈ B := ⟨(x,z),⟨hx,hzD,hu⟩,rfl⟩
    simp only [physical,Function.comp_apply,hn _ he,zero_mul]

end Mollify

/-- Positive smooth kernels of mass one, with mean conservation, strong
L² convergence and localization in every periodic open zero set. -/
theorem periodic_mollifiers (L : Lattice d) :
    ∃ k : ℕ → X d → ℝ,
      (∀ n, ContDiff ℝ ∞ (k n) ∧ periodic L (k n) ∧
        (∀ x, 0 ≤ k n x) ∧ (∀ x, (∫ z, k n (x-z) ∂periodMeasure L) = 1)) ∧
      ∀ f : X d → ℝ, MemLp f 2 (periodMeasure L) → periodic L f →
      (∀ n, (∫ x, conv L (k n) f x ∂periodMeasure L) = ∫ x, f x ∂periodMeasure L) ∧
      Tendsto (fun n => ∫ x, (conv L (k n) f x - f x)^2 ∂periodMeasure L)
        atTop (𝓝 0) ∧
      ∀ K U : Set (X d), IsCompact K → IsOpen U → K ⊆ U →
        periodic L (fun x => x ∈ U) →
        (∀ᵐ x ∂periodMeasure L, x ∈ U → f x = 0) →
        ∀ᶠ n in atTop, ∀ x ∈ K, conv L (k n) f x = 0 := by
  refine ⟨Mollify.physical L, fun n => ⟨Mollify.physical_smooth L n,
    Mollify.physical_periodic L n, fun x => Mollify.kernel_nonneg _ _,
    Mollify.physical_unit L n⟩, ?_⟩
  intro f hf _
  exact ⟨fun n => Mollify.conv_mean L n hf, Mollify.conv_tendsto L hf, Mollify.conv_vanish L⟩

end Milton.Elastic
