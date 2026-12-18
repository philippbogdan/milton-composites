import Milton.P4.Chamber
import Milton.P6.Phase
import Milton.P6.Windows

/-!
# Replication of fields by cubic symmetry

A column is permuted and signed, then its vector and argument undergo the
same motion. Replication commutes with the gradient projection. On a
measurable chamber it also respects phase projection and multiplies the
squared norm by the number of chambers.
-/

noncomputable section
namespace Milton.P4.Motion

open Milton.P6 MeasureTheory Filter Set
open scoped Milton.P6 Classical InnerProductSpace

def spread : (Ix → W) →ₗ[ℂ] (Ix → W) where
  toFun v i := ∑ r : Motion, r.push (r.act v i)
  map_add' v w := by
    funext i
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold act
    split <;> simp [add_comm]
  map_smul' a v := by
    funext i
    rw [Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold act
    split <;> simp

theorem spread_apply (v : Ix → W) (i : Ix) :
    spread v i = ∑ r : Motion, r.push (r.act v i) := rfl

theorem push_proj (r : Motion) (v : W) :
    r.push (G.starProjection v) = G.starProjection (r.push v) := by
  have hz := r.push_div (Submodule.sub_starProjection_mem_orthogonal (K := G) v)
  have he := G.starProjection_apply_eq_zero_iff.mpr hz
  rw [map_sub, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (r.push_grad (G.starProjection_apply_mem v)),
    sub_eq_zero] at he
  exact he.symm

theorem spread_proj (v : Ix → W) (i : Ix) :
    spread (fun j => G.starProjection (v j)) i = G.starProjection (spread v i) := by
  rw [spread_apply, spread_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold act
  split <;> simp only [map_neg, push_proj]

theorem spread_bound {v : Ix → W} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C) (i : Ix) :
    ‖spread v i‖ ≤ 48 * C := by
  rw [spread_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r : Motion, C := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [LinearIsometry.norm_map]
      unfold act
      split <;> simpa using hv (r.p i)
    _ = 48 * C := by simp [card]

theorem push_diag (r : Motion) (u : H) (i : Ix) :
    r.push (r.act (fun j => axis j u) i) = axis i (r.pull u) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · subst j
    rcases Bool.eq_false_or_eq_true (r.flip i) with hf | hf <;>
      simp [act, hf]
  · rcases Bool.eq_false_or_eq_true (r.flip i) with hf | hf <;>
      rcases Bool.eq_false_or_eq_true (r.flip j) with hg | hg <;>
      simp [act, hf, hg, h]

theorem spread_diag (u : H) (i : Ix) :
    spread (fun j => axis j u) i = axis i (∑ r : Motion, r.pull u) := by
  rw [spread_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ => r.push_diag u i

variable {U : Set T} [hMU : Fact (MeasurableSet U)]
    (hU : ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U)
    {S : Set T} [hMS : Fact (MeasurableSet S)] (hS : S ⊆ U)

omit hMU hMS in
theorem mem_saturation_iff {x : T} {r : Motion}
    (hut : ∃! m : Motion, m.inv.act x ∈ U) (hr : r.inv.act x ∈ U) (hs : S ⊆ U) :
    x ∈ saturation S ↔ r.inv.act x ∈ S := by
  simp only [saturation, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨q, hq⟩
    exact hut.unique (hs hq) hr ▸ hq
  · exact fun h => ⟨r, h⟩

omit hMU in
include hU hS hMS in
private theorem pull_mask_sum :
    ∑ r : Motion, r.pull (mask S) = mask (saturation S) := by
  have he (r : Motion) :
      ∀ᵐ x : T, r.pull (mask S) x = if r.inv.act x ∈ S then 1 else 0 := by
    filter_upwards [r.pull_ae (mask S), r.inv.preserve.quasiMeasurePreserving.ae
      (indicator2_ae hMS.out)] with x hx hy
    exact hx.trans hy
  apply Lp.ext
  filter_upwards [hU, eventually_all.mpr he, indicator2_ae (measurable_saturation hMS.out),
    Lp.coeFn_finsetSum Finset.univ (fun r : Motion => r.pull (mask S))] with x hx ha hb hc
  obtain ⟨r, hr⟩ := hx.exists
  rw [hc, Finset.sum_apply, Finset.sum_eq_single r]
  · rw [ha r, mask, hb, mem_saturation_iff hx hr hS]
  · intro q _ hn
    rw [ha q, ite_eq_right (fun h => hn (hx.unique (hS h) hr))]
  · simp

omit hMU in
include hU hS hMS in
theorem spread_axis (i : Ix) :
    spread (fun j => axis j (mask S)) i = axis i (mask (saturation S)) := by
  rw [spread_diag, pull_mask_sum hU hS]

omit hMU in
private theorem push_zero_off (r : Motion) {v : W} (hv : v ∈ phase U) (j : Ix) :
    ∀ᵐ x : T, r.inv.act x ∉ U → r.push v j x = 0 := by
  filter_upwards [r.push_ae v j, r.inv.preserve.quasiMeasurePreserving.ae (hv (r.p j))]
    with x hx hy
  intro h
  rw [hx]
  simp [act, hy h]

private theorem act_phase {v : Ix → W}
    (hv : ∀ i, (phase U).starProjection (v i) = v i) (r : Motion) (i : Ix) :
    r.act v i ∈ phase U := by
  have h := Submodule.starProjection_eq_self_iff.mp (hv (r.p i))
  unfold act
  split
  · exact (phase U).neg_mem h
  · exact h

omit hMU in
include hU hS in
private theorem push_phase [Fact (MeasurableSet (saturation S))]
    {v : W} (hv : v ∈ phase U) (r : Motion) :
    r.push ((phase S).starProjection v) = (phase (saturation S)).starProjection (r.push v) := by
  apply PiLp.ext
  intro j
  apply Lp.ext
  filter_upwards [hU, r.push_ae ((phase S).starProjection v) j, r.push_ae v j,
    r.inv.preserve.quasiMeasurePreserving.ae (phase_apply S v (r.p j)),
    phase_apply (saturation S) (r.push v) j,
    r.inv.preserve.quasiMeasurePreserving.ae (hv (r.p j))] with x hx h1 h2 h3 h4 h5
  rw [h1, h4, h2]
  by_cases hu : r.inv.act x ∈ U
  · rw [mem_saturation_iff hx hu hS]
    by_cases h : r.inv.act x ∈ S <;> simp [act, h3, h]
  · simp [act, h3, h5 hu]

include hU hS in
theorem spread_phase [Fact (MeasurableSet (saturation S))] {v : Ix → W}
    (hv : ∀ i, (phase U).starProjection (v i) = v i) (i : Ix) :
    spread (fun j => (phase S).starProjection (v j)) i =
      (phase (saturation S)).starProjection (spread v i) := by
  rw [spread_apply, spread_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← push_phase hU hS (act_phase hv r i)]
  unfold act
  split <;> simp only [map_neg]

omit hMU in
include hU in
private theorem orthogonal_push {v w : W} (hv : v ∈ phase U) (hw : w ∈ phase U)
    {r s : Motion} (hne : r ≠ s) : ⟪r.push v, s.push w⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hU, push_zero_off r hv j, push_zero_off s hw j] with x hx hr hs
  by_cases h : r.inv.act x ∈ U
  · rw [hs (fun h' => hne (hx.unique h h')), inner_zero_right, Pi.zero_apply]
  · rw [hr h, inner_zero_left, Pi.zero_apply]

include hU in
theorem spread_norm {v : Ix → W}
    (hv : ∀ i, (phase U).starProjection (v i) = v i) :
    ∑ i, ‖spread v i‖ ^ 2 = 48 * ∑ i, ‖v i‖ ^ 2 := by
  have he (i : Ix) : ‖spread v i‖ ^ 2 = ∑ r : Motion, ‖v (r.p i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, spread_apply, sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
      unfold act
      split <;> simp
    · intro s _ hn
      exact orthogonal_push hU (act_phase hv r i) (act_phase hv s i) hn.symm
    · simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [Equiv.sum_comp (g := fun i => ‖v i‖ ^ 2)]
  simp [card]

end Milton.P4.Motion
