import Milton.P8.Schur

/-! Order, concavity and continuity of the common upper response. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Filter Topology Set
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {R D M N : Tensor d} {f : ℝ}

theorem projection_quad_le (K : Submodule ℝ (V d)) (x : V d) :
    quad K.starProjection x ≤ ⟪x,x⟫_ℝ := by
  have h := K.inner_starProjection_left_eq_right x (K.starProjection x)
  rw [Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)] at h
  rw [quad, ← h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le x) _

theorem moment_quad_le (hm : M ∈ moments p R) (x : V d) : quad M x ≤ ⟪x,x⟫_ℝ := by
  have hs : Convex ℝ {N : Tensor d | quad N x ≤ ⟪x,x⟫_ℝ} := by
    intro A ha B hb a b h₁ h₂ hab
    change quad A x ≤ _ at ha
    change quad B x ≤ _ at hb
    change quad (a • A + b • B) x ≤ _
    rw [quad_add, quad_smul, quad_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb h₂)).trans
      (by rw [← add_mul,hab,one_mul])
  refine convexHull_min ?_ hs hm
  rintro _ ⟨n,_,rfl⟩
  exact projection_quad_le _ _

theorem upper_le_fD (hR : root D R) (hm : M ∈ moments p R)
    (hf : 0 < f) (hf1 : f < 1) (x : V d) :
    quad (upper R f M) x ≤ f * quad D x := by
  let z := R x
  let a := Real.sqrt (1-f)
  have ha : a*a = 1-f := Real.mul_self_sqrt (sub_nonneg.mpr hf1.le)
  have hv : z + a • ((-a) • z) = f • z := by
    rw [smul_smul, mul_neg, ha, neg_smul, sub_smul, one_smul]
    abel
  have hmin := (upper_minimum hR.1 (moment_psd hm) hf hf1 x).2
    (show _ ∈ _ from ⟨(-a) • z, rfl⟩)
  change quad (upper R f M) x ≤ ⟪z + a • ((-a) • z),z + a • ((-a) • z)⟫_ℝ +
    f * quad M ((-a) • z) at hmin
  rw [hv, v_inner_smul_left, v_inner_smul_right, quad_smul_vec, neg_sq, pow_two, ha] at hmin
  have hz : quad D x = ⟪z,z⟫_ℝ := by rw [root_quad hR, real_inner_self_eq_norm_sq]
  rw [hz]
  apply hmin.trans
  have hx := mul_le_mul_of_nonneg_left (moment_quad_le hm z)
    (mul_nonneg hf.le (sub_nonneg.mpr hf1.le))
  linarith

/-- Loewner concavity in the moment follows directly from a common
minimizing trial in the formula for the mixture. -/
theorem upper_mix_le (hR : pd R) (hm : psd M) (hn : psd N)
    (hf : 0 < f) (hf1 : f < 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (x : V d) :
    a * quad (upper R f M) x + b * quad (upper R f N) x ≤
      quad (upper R f (a • M + b • N)) x := by
  have hmn := psd_add (psd_smul ha hm) (psd_smul hb hn)
  obtain ⟨Y,hy⟩ := (upper_minimum hR hmn hf hf1 x).1
  have hM := (upper_minimum hR hm hf hf1 x).2 (show _ ∈ _ from ⟨Y,rfl⟩)
  have hN := (upper_minimum hR hn hf hf1 x).2 (show _ ∈ _ from ⟨Y,rfl⟩)
  apply (add_le_add (mul_le_mul_of_nonneg_left hM ha)
    (mul_le_mul_of_nonneg_left hN hb)).trans
  rw [← hy]
  dsimp only
  rw [quad_add, quad_smul, quad_smul]
  have he := congrArg (fun t => t * ⟪R x + Real.sqrt (1-f) • Y,
    R x + Real.sqrt (1-f) • Y⟫_ℝ) hab
  linarith only [he]

theorem tendsto_upper {ι : Type*} {l : Filter ι} {u : ι → Tensor d} {g : ι → ℝ}
    (hR : pd R) (hm : psd M) (hf : 0 < f) (hf1 : f < 1)
    (hu : Tendsto u l (𝓝 M)) (hg : Tendsto g l (𝓝 f)) :
    Tendsto (fun k => upper R (g k) (u k)) l (𝓝 (upper R f M)) := by
  have hq : Tendsto (fun k => ratio (g k)) l (𝓝 (ratio f)) :=
    (hg.const_sub 1).div hg hf.ne'
  have hk : Tendsto (fun k => shifted (u k) (g k)) l (𝓝 (shifted M f)) :=
    hu.add (hq.smul tendsto_const_nhds)
  have hi := tendsto_inverse (shifted_pd hm hf hf1) hk
  apply tendsto_of_basis_entry (stdOrthonormalBasis ℝ (V d))
  intro i j
  let b := stdOrthonormalBasis ℝ (V d)
  have he (x y : V d) (s : ℝ) (L : Tensor d) :
      ⟪x, upper R s L y⟫_ℝ = ⟪R x,R y⟫_ℝ -
        ratio s * ⟪R x,(shifted L s).inverse (R y)⟫_ℝ := by
    rw [upper_apply, hR.1, inner_sub_right, v_inner_smul_right]
  simp only [he]
  exact (hq.mul (((continuous_entry (R (b i)) (R (b j))).tendsto _).comp hi)).const_sub _

end Milton.P8
