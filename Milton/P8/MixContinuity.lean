import Milton.P8.MixLaw

/-!
The layer operator is continuous at every point of positive jump
compression. It stays between its two endpoints when they are ordered.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {A B C : Tensor d} {t : ℝ} {K : Submodule ℝ (V d)}
variable {ι : Type*} {l : Filter ι} {a b : ι → Tensor d} {s : ι → ℝ}

theorem tendsto_padded (K : Submodule ℝ (V d)) (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun i => padded K (a i)) l (𝓝 (padded K A)) := by
  apply tendsto_of_basis_entry (stdOrthonormalBasis ℝ (V d))
  intro i j
  let e := stdOrthonormalBasis ℝ (V d)
  have he (x y : V d) (C : Tensor d) :
      ⟪x, padded K C y⟫_ℝ = ⟪K.starProjection x, C (K.starProjection y)⟫_ℝ +
        ⟪x,Kᗮ.starProjection y⟫_ℝ := by
    rw [padded_apply, inner_add_right, (projection_psd K).1]
  simp only [he]
  exact (((continuous_entry (K.starProjection (e i)) (K.starProjection (e j))).tendsto _).comp ha).add_const _

theorem tendsto_jumpMatrix (K : Submodule ℝ (V d)) (ha : Tendsto a l (𝓝 A))
    (hb : Tendsto b l (𝓝 B)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => jumpMatrix K (a i) (b i) (s i)) l (𝓝 (jumpMatrix K A B t)) :=
  tendsto_padded K (((hs.const_sub 1).smul ha).add (hs.smul hb))

private theorem apply_limit {v : ι → V d} {F : V d}
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 F)) :
    Tendsto (fun i => a i (v i)) l (𝓝 (A F)) := by
  have hc : Continuous (fun x : Tensor d × V d => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (A,F)).comp (ha.prodMk_nhds hv)

theorem tendsto_layerJump_apply (hp : pd (jumpMatrix K A B t))
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hs : Tendsto s l (𝓝 t))
    (F : V d) : Tendsto (fun i => layerJump K (a i) (b i) (s i) F)
      l (𝓝 (layerJump K A B t F)) := by
  have hm := tendsto_inverse hp (tendsto_jumpMatrix K ha hb hs)
  have hF : Tendsto (fun _ : ι => F) l (𝓝 F) := tendsto_const_nhds
  have hx := (K.starProjection.continuous.tendsto _).comp
    ((apply_limit hb hF).sub (apply_limit ha hF))
  have h := (K.starProjection.continuous.tendsto _).comp (apply_limit hm hx)
  exact h

theorem tendsto_mix_apply (hp : pd (jumpMatrix K A B t))
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hs : Tendsto s l (𝓝 t))
    (F : V d) : Tendsto (fun i => mix K (a i) (b i) (s i) F)
      l (𝓝 (mix K A B t F)) := by
  have hJ := tendsto_layerJump_apply hp ha hb hs F
  have hF : Tendsto (fun _ : ι => F) l (𝓝 F) := tendsto_const_nhds
  have hr := hs.const_sub 1
  have h := (hs.smul (apply_limit ha (hF.add (hr.smul hJ)))).add
    (hr.smul (apply_limit hb (hF.sub (hs.smul hJ))))
  exact h

theorem tendsto_mix (hp : pd (jumpMatrix K A B t))
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => mix K (a i) (b i) (s i)) l (𝓝 (mix K A B t)) := by
  let e := stdOrthonormalBasis ℝ (V d)
  apply tendsto_of_basis_entry e
  intro i j
  exact (tendsto_const_nhds (x := e i)).inner (tendsto_mix_apply hp ha hb hs (e j))

theorem jumpMatrix_selfAdj (K : Submodule ℝ (V d)) (hA : selfAdj A) (hB : selfAdj B)
    (t : ℝ) : selfAdj (jumpMatrix K A B t) := by
  have hp := (projection_psd K).1
  have hC := selfAdj_add (selfAdj_smul (1-t) hA) (selfAdj_smul t hB)
  intro x y
  rw [jumpMatrix,padded_apply,padded_apply,inner_add_left,inner_add_right,
    hp,hC,hp,(projection_psd Kᗮ).1]

theorem mix_order (hA : psd A) (hB : psd B) (hle : psd (B-A))
    (hp : pd (jumpMatrix K A B t)) (ht : t ∈ Icc (0:ℝ) 1) :
    psd (mix K A B t - A) ∧ psd (B - mix K A B t) := by
  have hu := mix_selfAdj hA.1 hB.1 hp
  have hq := (psd_sub_iff hB.1 hA.1).mp hle
  have ht' := sub_nonneg.mpr ht.2
  rw [psd_sub_iff hu hA.1, psd_sub_iff hB.1 hu]
  constructor
  · intro F
    let j := layerJump K A B t F
    rw [← (mix_stationary hp F).value]
    have hj : t * quad A (F + (1-t) • j) + (1-t) * quad A (F - t • j) =
        quad A F + t * (1-t) * quad A j := by
      rw [quad_line hA.1, quad_sub_vec hA.1, map_smul, v_inner_smul_right, quad_smul_vec]
      ring
    have hh := mul_nonneg (mul_nonneg ht.1 ht') (hA.2 j)
    have hb := mul_le_mul_of_nonneg_left (hq (F - t • j)) ht'
    change quad A F ≤ t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j)
    linarith only [hj,hh,hb]
  · intro F
    have hupp := ((mix_stationary hp F).minimum hA hB ht.1 ht.2).2
      ⟨0,K.zero_mem,rfl⟩
    simp only [smul_zero, add_zero, sub_zero] at hupp
    linarith only [hupp, mul_le_mul_of_nonneg_left (hq F) ht.1]

end Milton.P8
