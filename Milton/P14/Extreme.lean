import Milton.P14.Singular
import Milton.P8.Schur

/-!
Reduction of the singular branches of Problem 14 to Problem 8 and
the uniform-moment theorem. The pure endpoints use no limit in f.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8 Set

variable {d : ℕ} {κ μ f : ℝ}

/-- One pair of physical tensors for the finite solid in both branches. -/
theorem material_eq_law (hd : 0 < d) (p : Phase) (hk : 0 < κ) (hm : 0 < μ) :
    material p (iso d κ μ) =
      law d (responseEigen p (d * κ)) (responseEigen p (2 * μ)) := by
  rw [← law_iso hd]
  cases p with
  | void => rfl
  | rigid => exact law_inverse hd (by positivity) (by positivity)

/-- The fixed-fraction section separates into two scalar intervals.
Both endpoints use one and the same moment in the matrix test. -/
theorem singularPair_limits (h8 : Milton.P8.Answer) (hu : UniformTest)
    (hd : d = 2 ∨ d = 3) (p : Phase) (hk : 0 < κ) (hm : 0 < μ)
    (hf : 0 < f) (hf' : f < 1) (x y : ℝ) :
    singularPair p (material p (iso d κ μ)) f x y ↔
      x ∈ Icc 0 (scalarLimit (responseEigen p (d * κ))
          (momentEigen p (κ / (κ + bulkShift d μ))) f) ∧
      y ∈ Icc 0 (scalarLimit (responseEigen p (2 * μ))
          (momentEigen p (μ / (μ + shearShift d κ μ))) f) := by
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < d := by omega
  have hR : root (material p (iso d κ μ)) (phaseRoot d p κ μ) := by
    rw [material_eq_law hd₀ p hk hm]
    exact phaseRoot_root hd₀ p hk hm
  have hT : isotropic (law d x y) (x / d) (y / 2) := iso_isotropic ..
  have ht := (h8 d hd κ μ hk hm (iso d κ μ) (iso_isotropic ..) p).2 f hf hf'
  have hM := uniform_psd hd p hk hm
  have ha : 0 ≤ responseEigen p (d * κ) := by
    cases p <;> simp only [responseEigen] <;> positivity
  have hb : 0 ≤ responseEigen p (2 * μ) := by
    cases p <;> simp only [responseEigen] <;> positivity
  have hs := (momentEigen_pos p hk (bulkShift_pos hd' hm)).le
  have ht' := (momentEigen_pos p hm (shearShift_pos d hk hm)).le
  rw [singularPair_iff, ht.1, hu hd p hk hm hT hR,
    block_iff_upper hR.1 hM hT.1 hf hf', phaseRoot, uniformMoment,
    devShare_eq hd hk hm, hydroShare, upper_law hd₀ ha hb hs ht' hf hf',
    law_sub, law_psd_iff hd', law_psd_iff hd', sub_nonneg, sub_nonneg,
    mem_Icc, mem_Icc]
  exact and_and_and_comm

theorem void_rectangle (h8 : Milton.P8.Answer) (hu : UniformTest)
    (hd : d = 2 ∨ d = 3) (hk : 0 < κ) (hm : 0 < μ)
    (hf : 0 < f) (hf' : f < 1) (x y : ℝ) :
    singularPair .void (iso d κ μ) f x y ↔
      x ∈ Icc 0 (d * f * κ * bulkShift d μ / (bulkShift d μ + (1-f) * κ)) ∧
      y ∈ Icc 0 (2 * f * μ * shearShift d κ μ / (shearShift d κ μ + (1-f) * μ)) := by
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h := singularPair_limits h8 hu hd .void hk hm hf hf' x y
  rw [void_limit hd₀ hk (bulkShift_pos hd' hm) hf hf',
    void_limit (by norm_num : (0 : ℝ) < 2) hm (shearShift_pos d hk hm) hf hf'] at h
  exact h

theorem rigid_rectangle (h8 : Milton.P8.Answer) (hu : UniformTest)
    (hd : d = 2 ∨ d = 3) (hk : 0 < κ) (hm : 0 < μ)
    (hf : 0 < f) (hf' : f < 1) (x y : ℝ) :
    singularPair .rigid (iso d κ μ).inverse f x y ↔
      x ∈ Icc 0 (f / (d * (κ + (1-f) * bulkShift d μ))) ∧
      y ∈ Icc 0 (f / (2 * (μ + (1-f) * shearShift d κ μ))) := by
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h := singularPair_limits h8 hu hd .rigid hk hm hf hf' x y
  rw [rigid_limit hd₀ hk (bulkShift_pos hd' hm) hf hf',
    rigid_limit (by norm_num : (0 : ℝ) < 2) hm (shearShift_pos d hk hm) hf hf'] at h
  exact h

/-- The positive solid used for the exact endpoints is the same one as
in each interior section. A zero rigid eigenvalue is zero compliance. -/
theorem extreme_of_uniform (h8 : Milton.P8.Answer) (hu : UniformTest) : Extreme := by
  intro d hd κ μ hk hm
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < d := by omega
  have hC := iso_pd d hk hm
  have hS := inverse_pd hC
  refine ⟨iso d κ μ, (iso d κ μ).inverse,
    ⟨hC, hS, fun F => ⟨inverse_apply hC F, apply_inverse hC F⟩⟩,
    iso_isotropic .., singularPair_zero hd' .void hC, singularPair_zero hd' .rigid hS,
    ?_, ?_, fun f hf => ⟨void_rectangle h8 hu hd hk hm hf.1 hf.2,
      rigid_rectangle h8 hu hd hk hm hf.1 hf.2⟩⟩
  · rw [← law_iso hd₀]
    exact singularPair_one hd' .void (by positivity) (by positivity)
  · rw [← law_iso hd₀, law_inverse hd₀ (by positivity) (by positivity)]
    exact singularPair_one hd' .rigid (by positivity) (by positivity)

end Milton.P14
