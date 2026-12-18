import Milton.P8.SmoothTests
import Milton.P8.Average
import Milton.P8.Convergence

/-! Average the complement of a common periodic opening and the energy
of each prepared field on that complement. The rescaling only acts on
the spatial variable and does not change the phase law. -/

noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {L : Lattice d} {c : Cell d} {p : Phase} {D : Tensor d}
  {F : V d} {z u : Field d} {W U O : Set (X d)} {ε δ : ℝ}

/-- The periodic opening copied at physical scale r, before trimming. -/
def copySet (W : Set (X d)) (r : ℝ) : Set (X d) := (fun x => r⁻¹ • x) ⁻¹' W

theorem copyOpen (hw : IsOpen W) (r : ℝ) : IsOpen (copySet W r) :=
  hw.preimage (show Continuous (fun x : X d => r⁻¹ • x) from continuous_id.const_smul r⁻¹)

theorem copy_integral (hw : IsOpen W) (g : X d → ℝ) (r : ℝ) :
    (∫ x in openCube d, Wᶜ.indicator g (r⁻¹ • x)) =
      ∫ x in openCube d \ copySet W r, g (r⁻¹ • x) := by
  have he : (fun x => Wᶜ.indicator g (r⁻¹ • x)) =
      (copySet W r)ᶜ.indicator (fun x => g (r⁻¹ • x)) := by
    funext x
    by_cases hx : r⁻¹ • x ∈ Wᶜ
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ (copySet W r)ᶜ from hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ (copySet W r)ᶜ from hx)]
  have hm := (copyOpen hw r).measurableSet.compl
  rw [he, integral_indicator hm, Measure.restrict_restrict hm, inter_comm, ← Set.sdiff_eq]

theorem copy_average (hw : IsOpen W) (hp : periodic L (fun x => x ∈ W))
    {g : X d → ℝ} (hm : Measurable g) (hg : periodic L g)
    (hb : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    Tendsto (fun r : ℝ => ∫ x in openCube d \ copySet W r, g (r⁻¹ • x))
      (𝓝[>] 0) (𝓝 (∫ y in Wᶜ, g y ∂periodMeasure L)) := by
  have hper : periodic L (Wᶜ.indicator g) := by
    intro n x
    have h : (x + L (fun i => ↑(n i)) ∈ Wᶜ) = (x ∈ Wᶜ) := congrArg Not (hp n x)
    by_cases hx : x ∈ Wᶜ
    · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx,hg n x]
    · rw [indicator_of_notMem (mt h.mp hx),indicator_of_notMem hx]
  have hbound : ∃ B : ℝ, ∀ x, |Wᶜ.indicator g x| ≤ B := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨|B|,fun x => ?_⟩
    by_cases hx : x ∈ Wᶜ
    · rw [indicator_of_mem hx]
      exact (hB _).trans (le_abs_self _)
    · rw [indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  have h := periodic_average (hm.indicator hw.measurableSet.compl) hper hbound
  simp only [copy_integral hw, integral_indicator hw.measurableSet.compl] at h
  exact h

theorem copy_fraction (hw : IsOpen W) (hp : periodic L (fun x => x ∈ W)) :
    Tendsto (fun r : ℝ => cubeFrac (copySet W r))
      (𝓝[>] 0) (𝓝 ((periodMeasure L).real Wᶜ)) := by
  have h := copy_average hw hp (g := fun _ => 1)
    measurable_const (fun _ _ => rfl) ⟨1,fun _ => by simp⟩
  simpa only [cubeFrac, setIntegral_const, smul_eq_mul, mul_one] using h

theorem copy_cost (hw : IsOpen W) (hp : periodic c.lattice (fun x => x ∈ W))
    (hu : Prepared c p D F z W ε u) :
    Tendsto (fun r : ℝ => cubeCost (copySet W r) D (fun x => u (r⁻¹ • x)))
      (𝓝[>] 0) (𝓝 (∫ y in Wᶜ, quad D (u y) ∂c.avg)) := by
  obtain ⟨B,_,hb,_⟩ := hu.copies
  have hq : Continuous (fun x => quad D (u x)) :=
    hu.continuous.inner (D.continuous.comp hu.continuous)
  apply copy_average hw hp hq.measurable
  · intro n x
    exact congrArg (quad D) (hu.per n x)
  · refine ⟨‖D‖ * B^2, fun x => ?_⟩
    exact (abs_quad_le_norm D (u x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) _) (norm_nonneg D))

theorem integrable_on_cube {g : X d → ℝ} (hg : Continuous g) (hU : U ⊆ openCube d) :
    IntegrableOn g U volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedCube _)).mono_set
    (hU.trans (openCube_subset _))

theorem cube_finite (hU : U ⊆ openCube d) : volume U ≠ ⊤ :=
  measure_ne_top_of_subset hU (by simp [volume_openCube])

theorem rim_difference (ho : IsOpen O) (hw : IsOpen W) (hu : IsOpen U)
    (hoq : O ⊆ openCube d) (huo : U ⊆ O ∩ W)
    (hd : volume.real (openCube d) - volume.real O ≤ δ)
    (hd' : volume.real (O ∩ W) - volume.real U ≤ δ) :
    volume.real (openCube d \ U) - volume.real (O \ W) ≤ 2*δ ∧
      |cubeFrac U - cubeFrac W| ≤ 2*δ := by
  have huq := (huo.trans inter_subset_left).trans hoq
  have hoe : O \ W = O \ (O ∩ W) := by ext x; simp
  have hdiff : volume.real (openCube d \ U) - volume.real (O \ W) ≤ 2*δ := by
    rw [hoe, measureReal_sdiff huq hu.measurableSet (cube_finite Subset.rfl),
      measureReal_sdiff inter_subset_left (ho.inter hw).measurableSet (cube_finite hoq)]
    linarith only [hd,hd']
  have hlo : cubeFrac W ≤ cubeFrac U :=
    measureReal_mono (sdiff_subset_sdiff Subset.rfl (huo.trans inter_subset_right))
      (cube_finite sdiff_subset)
  have hhi : volume.real (O \ W) ≤ cubeFrac W :=
    measureReal_mono (sdiff_subset_sdiff hoq Subset.rfl) (cube_finite sdiff_subset)
  refine ⟨hdiff,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (sub_le_sub_left hhi _).trans hdiff

end Milton.P8.Rim
