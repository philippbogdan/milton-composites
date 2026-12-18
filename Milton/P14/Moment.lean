import Milton.P14.Direction
import Milton.Common.Design

/-!
The uniform moment is a single finite convex combination, independent
of all test fields. Use integer lines as representatives, normalize each
line only when inserting it in the physical moment set.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.Bounds.Spherical
open Milton.P8 Set
open scoped InnerProductSpace

variable {d N : ℕ} {κ μ : ℝ} {n : X d} {R : Tensor d}

theorem proj_gamma (hd : 2 ≤ d) (hk : 0 < κ) (hm : 0 < μ)
    (hR : root (iso d κ μ) R) (hn : n ≠ 0) (F : V d) :
    proj R n F = R (gamma (2*μ) (κ+bulkShift d μ) n (R F)) := by
  have hd₀ : 0 < d := by omega
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨_, gamma_jump _ _ n (R F), rfl⟩
  · rw [mem_map_orthogonal_iff hR.1, map_sub, hR.2, mem_orthogonal_strainJump]
    exact gamma_stress (by positivity) (add_pos hk (bulkShift_pos hd hm))
      (iso_as_host hd₀ κ μ) hn (R F)

theorem weighted_proj (D : Design d N) (hd : d = 2 ∨ d = 3)
    (hk : 0 < κ) (hm : 0 < μ) :
    ∑ i, D.cost i • proj (phaseRoot d .void κ μ) (axis (D.freq i)) =
      law d (hydroShare d κ μ) (devShare d κ μ) := by
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  let R := phaseRoot d .void κ μ
  have hR : root (iso d κ μ) R := by
    rw [← law_iso hd₀]
    exact phaseRoot_root hd₀ .void hk hm
  have he : R.comp ((law d (d*(κ+bulkShift d μ))⁻¹ (2*(μ+shearShift d κ μ))⁻¹).comp R) =
      law d (hydroShare d κ μ) (devShare d κ μ) := by
    dsimp only [R,phaseRoot,responseEigen]
    rw [law_comp hd₀, law_comp hd₀, hydroShare, devShare_eq hd hk hm]
    congr 1
    · rw [← mul_assoc, mul_right_comm, ← sq, Real.sq_sqrt (mul_pos hd' hk).le]
      rw [← div_eq_mul_inv, mul_div_mul_left _ _ hd'.ne']
    · rw [← mul_assoc, mul_right_comm, ← sq, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*μ)]
      rw [← div_eq_mul_inv, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply ContinuousLinearMap.ext
  intro F
  rw [← he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← avg_gamma_law D hd hk hm, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_apply, map_smul]
    exact congrArg (fun Z : V d => D.cost i • Z) (proj_gamma (by omega) hk hm hR
      (frequency_ne_zero (cube d) (D.nonzero i)) F)

theorem weighted_direction_mem (D : Design d N) (p : Phase) (R : Tensor d) :
    (∑ i, D.cost i • direction p R (axis (D.freq i))) ∈ moments p R := by
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => (D.pos i).le) D.mass ?_
  intro i _
  have hn : axis (D.freq i) ≠ 0 := frequency_ne_zero _ (D.nonzero i)
  obtain ⟨m,hm,he⟩ := normalize_jump p hn
  apply subset_convexHull ℝ _
  exact ⟨m, hm, congrArg
    (fun K : Submodule ℝ (V d) => ((K.map R.toLinearMap)ᗮ).starProjection) he.symm⟩

theorem uniformMoment_mem (hd : d = 2 ∨ d = 3) (p : Phase) (hk : 0 < κ) (hm : 0 < μ) :
    uniformMoment d p κ μ ∈ moments p (phaseRoot d p κ μ) := by
  obtain ⟨N,⟨D⟩⟩ := design_exists hd
  have h := weighted_direction_mem D p (phaseRoot d p κ μ)
  have hd₀ : 0 < d := by omega
  cases p with
  | rigid =>
    simp only [direction_rigid hd₀ hk hm, weighted_proj D hd hk hm] at h
    exact h
  | void =>
    simp only [direction_void, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      D.mass, one_smul, weighted_proj D hd hk hm] at h
    rw [← law_id d, law_sub] at h
    exact h

end Milton.P14
