import Milton.Common.PhysicalScale
import Milton.P8.RimSmall

/-!
# Localized copies

The same cutoff and scale can be used for finitely many loads and either
phase. A local correction of zero physical integral preserves its load.
-/
noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ} {L : Lattice d} {A z : Field d} {p : Phase}
  {F : V d} {ζ : X d → ℝ}

theorem correction_mean (F : V d) {σ : Field d}
    (hs : Continuous σ) (hz : ∀ x ∉ openCube d, σ x = 0)
    (hm : (∫ x, σ x) = 0) :
    (∫ x in openCube d, F + σ x) = F := by
  have ht : IntegrableOn σ (openCube d) :=
    (hs.continuousOn.integrableOn_compact (isCompact_closedCube d)).mono_set (openCube_subset d)
  have hf : IntegrableOn (fun _ : X d => F) (openCube d) :=
    integrableOn_const (by simp [volume_openCube])
  rw [integral_add hf ht, setIntegral_const, Measure.real, volume_openCube,
    ENNReal.toReal_one, one_smul, setIntegral_eq_integral_of_forall_compl_eq_zero hz, hm, add_zero]

theorem copies_of_error (hc : Continuous A) (hp : periodic L A)
    (he : ∀ x, z x = F + A x)
    (h : ∀ ζ : X d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ openCube d →
      ∃ τ : ℝ → Field d, errorSmall A ζ τ ∧
        ∀ r : ℝ, 0 < r → Continuous (τ r) ∧
          (∀ x, ζ =ᶠ[𝓝 x] (fun _ => 1) → τ r x = A (r⁻¹ • x)) ∧
          localTest p F (fun x => F + τ r x)) : Copies p F z := by
  obtain ⟨B,hB,hb⟩ := periodic_bound hc hp
  refine ⟨‖F‖ + d*(B+1), by positivity, fun K hk hku => ?_⟩
  obtain ⟨ζ,hs,hc,ht,hr,ho⟩ := smooth_cutoff hk (isOpen_openCube _) hku
  obtain ⟨τ,herr,htau⟩ := h ζ hs hc ht
  filter_upwards [herr.bound hB hb hr, self_mem_nhdsWithin] with r hb' hr'
  obtain ⟨hc',he',hl⟩ := htau r hr'
  refine ⟨_,hl,continuous_const.add hc',fun x hx => ?_,fun x hx => ?_⟩
  · rw [he' _ (ho x hx), he]
  · exact (norm_add_le _ _).trans (add_le_add_right (hb' x hx) _)

theorem scale_partial (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : 0 < r)
    (i : Fin d) (x : X d) :
    partialX i (fun y => ζ (r • y)) (r⁻¹ • x) = r * partialX i ζ x := by
  rw [partialX_scale hζ, smul_inv_smul₀ hr.ne']

theorem scale_partial_twice (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : 0 < r)
    (i j : Fin d) (x : X d) :
    partialX i (partialX j (fun y => ζ (r • y))) (r⁻¹ • x) =
      r^2 * partialX i (partialX j ζ) x := by
  rw [partialX_scale_twice hζ, smul_inv_smul₀ hr.ne']

end Milton.P8.Rim
