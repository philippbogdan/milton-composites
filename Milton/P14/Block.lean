import Milton.P14.Direction

/-!
The common-moment inequality can be tested in every multiple of one
load. At an isotropic response, summing all deviatoric tests and using
the fixed moment identities suffices for the full quadratic form.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8
open scoped InnerProductSpace

variable {d : ℕ} {κ μ f x y : ℝ} {X M T : Tensor d}

theorem law_hydro (hd : 0 < d) (a b : ℝ) :
    law d a b (hydro d) = a • hydro d := by
  rw [hydro_eq_eye, map_smul, law_apply_eye hd, smul_comm]

theorem law_dev (B : Loads d) (i : Fin (q d)) (a b : ℝ) :
    law d a b (B.dev i) = b • B.dev i := by
  rw [law_apply, B.traceless i, mul_zero, zero_div, zero_smul, add_zero]

theorem law_cost (hd : 0 < d) (hT : isotropic T x y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ m n, ∀ Z, quad T ((law d a b).inverse Z) = quad (law d m n) Z := by
  have h := (law_pd hd (inv_pos.mpr ha) (inv_pos.mpr hb)).1
  refine ⟨a⁻¹ * (d*x) * a⁻¹, b⁻¹ * (2*y) * b⁻¹, fun Z => ?_⟩
  rw [law_inverse hd ha hb, hT.eq_iso, ← law_iso hd, quad, quad, ← h,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, law_comp hd, law_comp hd]

def testCost (X M : Tensor d) (f : ℝ) (Z Y : V d) : ℝ :=
  ⟪Z,Z⟫_ℝ - quad X Z + 2 * Real.sqrt (1-f) * ⟪Z,Y⟫_ℝ +
    (1-f) * ⟪Y,Y⟫_ℝ + f * quad M Y

def scalarCost (x m f a b : ℝ) : ℝ :=
  a^2 - x * a^2 + 2 * Real.sqrt (1-f) * (a*b) + (1-f) * b^2 + f * b^2 * m

theorem scalar_axis {F : V d} (hu : ⟪F,F⟫_ℝ = 1) (he : X F = x • F)
    (M : Tensor d) (f a b : ℝ) :
    testCost X M f (a • F) (b • F) = scalarCost x (quad M F) f a b := by
  simp only [testCost, scalarCost, quad, map_smul, he, tensor_inner_smul_left,
    tensor_inner_smul_right, hu]
  ring

theorem scalar_shear (hd : d = 2 ∨ d = 3) (B : Loads d)
    (he : ∀ i, X (B.dev i) = x • B.dev i)
    {m : ℝ} (hm : (∑ i, quad M (B.dev i)) = q d * m)
    (h : ∀ Z Y, 0 ≤ testCost X M f Z Y) (a b : ℝ) :
    0 ≤ scalarCost x m f a b := by
  have hq : 0 < (q d:ℝ) := Nat.cast_pos.mpr (q_pos hd)
  have hc (i : Fin (q d)) : 0 ≤ scalarCost x (quad M (B.dev i)) f a b := by
    rw [← scalar_axis (B.dev_unit i) (he i)]
    apply h
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)
  apply nonneg_of_mul_nonneg_right _ hq
  convert hs using 1
  simp only [scalarCost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hm]
  ring

theorem inner_loads (B : Loads d) (F G : V d) :
    ⟪F,G⟫_ℝ = ⟪hydro d,F⟫_ℝ * ⟪hydro d,G⟫_ℝ +
      ∑ i, ⟪B.dev i,F⟫_ℝ * ⟪B.dev i,G⟫_ℝ := by
  conv_lhs => rw [B.complete F]
  simp only [inner_add_left, sum_inner, tensor_inner_smul_left]

theorem quad_loads (hd : 0 < d) (B : Loads d) (m n : ℝ) (F : V d) :
    quad (law d m n) F = m * ⟪hydro d,F⟫_ℝ^2 +
      ∑ i, n * ⟪B.dev i,F⟫_ℝ^2 := by
  have h := congrArg (law d m n) (B.complete F)
  simp only [map_add, map_sum, map_smul, law_hydro hd, law_dev] at h
  rw [quad, h, inner_add_right, inner_sum]
  congr 1
  · rw [tensor_inner_smul_right, tensor_inner_smul_right, real_inner_comm F]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_inner_smul_right, tensor_inner_smul_right, real_inner_comm F]
    ring

theorem testCost_law (hd : 0 < d) (B : Loads d) (x y m n f : ℝ) (Z Y : V d) :
    testCost (law d x y) (law d m n) f Z Y =
      scalarCost x m f ⟪hydro d,Z⟫_ℝ ⟪hydro d,Y⟫_ℝ +
      ∑ i, scalarCost y n f ⟪B.dev i,Z⟫_ℝ ⟪B.dev i,Y⟫_ℝ := by
  rw [testCost, loads_sq B Z, loads_sq B Y, quad_loads hd B, quad_loads hd B,
    inner_loads B Z Y]
  simp only [scalarCost, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem block_uniform (hd : d = 2 ∨ d = 3) (p : Phase)
    (hk : 0 < κ) (hm : 0 < μ) (hT : isotropic T x y)
    (hM : M ∈ moments p (phaseRoot d p κ μ))
    (h : block (phaseRoot d p κ μ) f M T) :
    block (phaseRoot d p κ μ) f (uniformMoment d p κ μ) T := by
  have hd₀ : 0 < d := by omega
  obtain ⟨B⟩ := loads_nonempty hd
  obtain ⟨he,hi⟩ := moment_stats hd hk hm B p hM
  have ha : 0 < Real.sqrt (responseEigen p (d*κ)) := by
    cases p <;> simp only [responseEigen] <;> positivity
  have hb : 0 < Real.sqrt (responseEigen p (2*μ)) := by
    cases p <;> simp only [responseEigen] <;> positivity
  obtain ⟨u,v,hc⟩ := law_cost hd₀ hT ha hb
  simp only [block, phaseRoot, hc] at h ⊢
  change ∀ Z Y, 0 ≤ testCost (law d u v) M f Z Y at h
  intro Z Y
  change 0 ≤ testCost (law d u v) (uniformMoment d p κ μ) f Z Y
  rw [uniformMoment,testCost_law hd₀ B]
  apply add_nonneg
  · rw [← he, ← scalar_axis (hydro_unit hd₀) (law_hydro hd₀ u v)]
    apply h
  · exact Finset.sum_nonneg fun i _ =>
      scalar_shear hd B (fun j => law_dev B j u v) hi h _ _

end Milton.P14
