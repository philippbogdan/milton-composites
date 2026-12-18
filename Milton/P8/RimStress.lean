import Milton.P8.RimScale
import Milton.Common.StressLocalization

/-!
# Smooth equilibrium stresses on small copies

Localize the unscaled potential with the cutoff pulled back by the
dilation, then scale the entire stress back. Each cutoff derivative
therefore comes with a positive power of the copy size.
-/
noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic Milton.Elastic.StressPotential MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {A z : Field d} {F : V d}
  {ζ : X d → ℝ} {r : ℝ}

def copiedStress (L : Lattice d) (A : Field d) (ζ : X d → ℝ) (r : ℝ) : Field d :=
  fun x => localized L (fun y => ζ (r • y)) A (r⁻¹ • x)

theorem stress_error (hA : SmoothEquilibrium L A) (hζ : ContDiff ℝ ∞ ζ) :
    errorSmall A ζ (copiedStress L A ζ) := by
  intro i j
  have cross (a b : Fin d) : Small (fun r x =>
      ∑ k, r * partialX k ζ x * first L A a k b (r⁻¹ • x)) := by
    apply Small.sum
    exact fun k _ => Small.product tendsto_scale (partialX_contDiff hζ k).continuous
      (first_smooth hA a k b).continuous (first_per hA a k b)
  have lastTerm : Small (fun r x =>
      ∑ k, ∑ l, r^2 * partialX k (partialX l ζ) x * second L A i k j l (r⁻¹ • x)) := by
    apply Small.sum
    intro k _
    apply Small.sum
    exact fun l _ => Small.product tendsto_square
      (partialX_contDiff (partialX_contDiff hζ l) k).continuous
      (second_smooth hA i k j l).continuous (second_per hA i k j l)
  apply (((cross i j).add (cross j i)).add lastTerm).congr
  intro r hr x
  change entryFn (localized L (fun y => ζ (r • y)) A) i j (r⁻¹ • x) - _ = _
  have hrζ : ContDiff ℝ ∞ (fun y => ζ (r • y)) :=
    hζ.comp (by fun_prop)
  rw [localized_entry hA hrζ, smul_inv_smul₀ hr.ne']
  simp only [scale_partial hζ hr, scale_partial_twice hζ hr]
  ring

theorem copiedStress_support (hr : 0 < r) :
    tsupport (copiedStress L A ζ r) ⊆ tsupport ζ := by
  intro x hx
  have h₁ : r⁻¹ • x ∈ tsupport (localized L (fun y => ζ (r • y)) A) :=
    tsupport_preimage_subset (f := localized L (fun y => ζ (r • y)) A)
      (g := fun x => r⁻¹ • x) (by fun_prop) hx
  have h₂ : r • (r⁻¹ • x) ∈ tsupport ζ :=
    tsupport_preimage_subset (f := ζ) (g := fun x => r • x)
      (by fun_prop) (localized_support _ _ _ h₁)
  rwa [smul_inv_smul₀ hr.ne'] at h₂

theorem copiedStress_div (hA : SmoothEquilibrium L A) (hζ : ContDiff ℝ ∞ ζ)
    (r : ℝ) (x : X d) (i : Fin d) :
    ∑ j, partialX j (entryFn (copiedStress L A ζ r) i j) x = 0 := by
  have hrζ : ContDiff ℝ ∞ (fun y => ζ (r • y)) :=
    hζ.comp (by fun_prop)
  have he (j : Fin d) :
      partialX j (entryFn (copiedStress L A ζ r) i j) x =
      r⁻¹ * partialX j (entryFn (localized L (fun y => ζ (r • y)) A) i j) (r⁻¹ • x) :=
    partialX_scale (contDiff_coeff (localized_smooth hA hrζ) i j) r⁻¹ j x
  simp_rw [he]
  rw [← Finset.mul_sum, localized_div hA hrζ, mul_zero]

theorem copiedStress_mean (hA : SmoothEquilibrium L A) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (hr : 0 < r) :
    (∫ x, copiedStress L A ζ r x) = 0 := by
  have hrζ : ContDiff ℝ ∞ (fun y => ζ (r • y)) :=
    hζ.comp (by fun_prop)
  have hk : HasCompactSupport (fun y => ζ (r • y)) := by
    have h : IsCompact ((physicalScale d hr) ⁻¹' tsupport ζ) :=
      (physicalScale d hr).isCompact_preimage.mpr hc
    exact h.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_preimage_subset (f := ζ) (physicalScale d hr).continuous)
  unfold copiedStress
  rw [integral_inv_scale hr, localized_mean hA hrζ hk, smul_zero]

theorem stress_copies (hA : SmoothEquilibrium L A)
    (he : ∀ x, z x = F + A x) : Copies .rigid F z := by
  apply copies_of_error hA.smooth.continuous hA.per he
  intro ζ hs hc ht
  refine ⟨copiedStress L A ζ, stress_error hA hs, fun r hr => ?_⟩
  have hrζ : ContDiff ℝ ∞ (fun y => ζ (r • y)) :=
    hs.comp (by fun_prop)
  have hσ : ContDiff ℝ ∞ (copiedStress L A ζ r) :=
    (localized_smooth hA hrζ).comp (by fun_prop)
  have hsup : tsupport (copiedStress L A ζ r) ⊆ openCube d :=
    (copiedStress_support hr).trans ht
  refine ⟨hσ.continuous, fun x hx => ?_,
    correction_mean F hσ.continuous (fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (hsup h))) (copiedStress_mean hA hs hc hr), ?_⟩
  · apply localized_eq hA hrζ
    have ht : Tendsto (fun y : X d => r • y) (𝓝 (r⁻¹ • x)) (𝓝 x) := by
      simpa only [smul_inv_smul₀ hr.ne'] using
        (show Continuous (fun y : X d => r • y) by fun_prop).tendsto
          (r⁻¹ • x)
    exact hx.comp_tendsto ht
  · exact ⟨copiedStress L A ζ r, hσ, hsup, copiedStress_div hA hs r, fun _ => rfl⟩

theorem smooth_stress_copies (hs : ContDiff ℝ ∞ z) (hp : periodic L z)
    (hm : (∫ x, z x ∂periodMeasure L) = F)
    (hd : ∀ x i, ∑ j, partialX j (entryFn z i j) x = 0) : Copies .rigid F z := by
  let A : Field d := fun x => z x - F
  have hA : SmoothEquilibrium L A := by
    refine ⟨hs.sub contDiff_const, fun n x => by simp only [A,hp n x], ?_, ?_⟩
    · let : IsProbabilityMeasure (periodMeasure L) := probability_period L
      unfold A
      rw [integral_sub (integrable_period_continuous L hs.continuous) (integrable_const _),
        hm, integral_const, probReal_univ, one_smul, sub_self]
    · intro x i
      have he (j : Fin d) : partialX j (entryFn A i j) x = partialX j (entryFn z i j) x := by
        change partialX j (fun y => entryFn z i j y - F.val (i,j)) x = _
        rw [partialX_sub (f := entryFn z i j) (g := fun _ => F.val (i,j)) (contDiff_coeff hs i j) contDiff_const, partialX_const, sub_zero]
      simp_rw [he]
      exact hd x i
  exact stress_copies hA (fun x => by unfold A; rw [add_comm, sub_add_cancel])

end Milton.P8.Rim
