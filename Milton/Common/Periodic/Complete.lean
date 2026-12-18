import Milton.Common.Periodic.Space

/-! Orthogonality and completeness for both signs. Removing the mean of
any field orthogonal to one fluctuation space leaves precisely a field
in the other closed space. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory UnitAddTorus
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign}

theorem meanField_sub (x y : L2Field d) :
    meanField d (x - y) = meanField d x - meanField d y := by
  apply ext_inner_left ℝ
  intro F
  rw [meanField_inner, inner_sub_right, inner_sub_right, meanField_inner, meanField_inner]

theorem meanField_integral (z : L2Field d) : meanField d z = ∫ t, z t := by
  apply ext_inner_left ℝ
  intro F
  rw [meanField_inner, L2.inner_def, ← integral_inner ((Lp.memLp z).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [constantField_ae F] with t ht
  rw [ht]

def component (k : Frequency d) (b : Bool) (z : L2Field d) : V d :=
  ∫ t, mode k b t • z t

theorem component_inner (k : Frequency d) (b : Bool) (z : L2Field d) (F : V d) :
    ⟪F, component k b z⟫_ℝ = ∫ t, mode k b t * ⟪F, z t⟫_ℝ := by
  have hm : MemLp (mode k b) 2 volume :=
    (mode_continuous k b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun t => mode k b t • z t) volume :=
    memLp_one_iff_integrable.mp (hm.smul (Lp.memLp z))
  rw [component, ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards with t
  exact real_inner_smul_right F (z t) (mode k b t)

theorem component_orthogonal {k : Frequency d} (hk : k ≠ 0) (b : Bool)
    {z : L2Field d} (hz : z ∈ (fluctuations K σ)ᗮ) :
    component k b z ∈ (symbolSpace σ (frequency K k))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro F hF
  let v : Wave d := fun t => mode k b t • F
  have hv : v ∈ modes K σ := mem_modes_single hk (mem_symbolSpace.mp hF) b
  have hm := wave_memLp (modes_continuous hv)
  have he := fluctuations_orthogonal_iff.mp hz (hm.toLp v)
    ⟨v,hv,hm.coeFn_toLp⟩
  rw [L2.inner_def] at he
  rw [component_inner]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]
  exact (real_inner_smul_left F (z t) (mode k b t)).symm

theorem components_total {z : L2Field d} (h : ∀ k b, component k b z = 0) : z = 0 := by
  have he (F : V d) : ∀ᵐ t, ⟪F,z t⟫_ℝ = 0 := by
    have hu : MemLp (fun t => ⟪F,z t⟫_ℝ) 2 volume := (innerSL ℝ F).comp_memLp z
    apply mode_complete hu
    intro k b
    rw [← component_inner, h, inner_zero_right]
  let B := stdOrthonormalBasis ℝ (V d)
  have hb : ∀ᵐ t, ∀ i, ⟪B i,z t⟫_ℝ = 0 := ae_all_iff.mpr fun i => he (B i)
  apply Lp.ext
  filter_upwards [hb, Lp.coeFn_zero (V d) 2 (volume : Measure (T d))] with t ht h₀
  rw [h₀, Pi.zero_apply]
  exact (B.sum_repr' (z t)).symm.trans (by simp [ht])

theorem three_spaces_total {z : L2Field d} (hm : meanField d z = 0)
    (h₁ : z ∈ (fluctuations K σ)ᗮ)
    (h₂ : z ∈ (fluctuations K σ.flip)ᗮ) : z = 0 := by
  apply components_total
  intro k b
  by_cases hk : k = 0
  · subst k
    rw [meanField_integral] at hm
    cases b <;> simp [component, mode, mFourier_zero, hm]
  have ha := component_orthogonal hk b h₁
  rw [symbolSpace_orthogonal] at ha
  have hb := component_orthogonal hk b h₂
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hb _ ha)

/-- Exact complementary decomposition, valid for every reciprocal lattice. -/
theorem orthogonal_split {z : L2Field d} (hz : z ∈ (fluctuations K σ)ᗮ) :
    z - constantField d (meanField d z) ∈ fluctuations K σ.flip := by
  let U := fluctuations K σ.flip
  let : CompleteSpace U := (fluctuations_closed K σ.flip).completeSpace_coe
  let x := z - constantField d (meanField d z)
  let y := U.starProjection x
  have hy : y ∈ fluctuations K σ.flip := (U.orthogonalProjectionOnto x).property
  have hy' : y ∈ (fluctuations K σ)ᗮ := by
    simpa only [Sign.flip_flip] using opposite_orthogonal K σ.flip hy
  have hx : x ∈ (fluctuations K σ)ᗮ :=
    (fluctuations K σ)ᗮ.sub_mem hz (constant_orthogonal K σ _)
  have h₁ : x - y ∈ (fluctuations K σ)ᗮ := (fluctuations K σ)ᗮ.sub_mem hx hy'
  have h₂ : x - y ∈ (fluctuations K σ.flip)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hm : meanField d (x - y) = 0 := by
    rw [meanField_sub, fluctuations_mean_zero hy]
    unfold x
    rw [meanField_sub, meanField_constantField, sub_self, sub_zero]
  change x ∈ fluctuations K σ.flip
  rw [sub_eq_zero.mp (three_spaces_total hm h₁ h₂)]
  exact hy

end Milton.Bounds
