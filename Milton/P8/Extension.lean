import Milton.P8.ReleaseLimit
import Milton.P8.DualRange
import Milton.P8.Approx

/-! Extending a singular tensor on its kernel. A strictly feasible target
admits a positive definite strictly feasible extension with the same
direct and inverse readings on the retained range. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Filter Set Topology
open scoped InnerProductSpace

variable {d : ℕ} {S D : Tensor d} {δ f : ℝ} {p : Phase}

def extendKernel (S : Tensor d) (δ : ℝ) : Tensor d :=
  S + δ • (LinearMap.range S.toLinearMap)ᗮ.starProjection

theorem extendKernel_selfAdj (hS : selfAdj S) (δ : ℝ) : selfAdj (extendKernel S δ) :=
  selfAdj_add hS (selfAdj_smul _ (projection_psd _).1)

theorem extendKernel_on_range (δ : ℝ) {x : V d} (hx : x ∈ LinearMap.range S.toLinearMap) :
    extendKernel S δ x = S x := by
  have hp : (LinearMap.range S.toLinearMap)ᗮ.starProjection x = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hx
  rw [extendKernel, add_apply, smul_apply, hp,
    smul_zero, add_zero]

theorem extendKernel_pd (hs : psd S) (hδ : 0 < δ) : pd (extendKernel S δ) := by
  refine ⟨extendKernel_selfAdj hs.1 _, fun x hx => ?_⟩
  let R := LinearMap.range S.toLinearMap
  have hP := projection_psd Rᗮ
  rw [extendKernel, quad_add, quad_smul]
  rcases (hs.2 x).eq_or_lt with hz | hpos
  · have he := (orthogonal_range_iff hs.1 x).mpr ((quad_eq_zero_iff hs x).mp hz.symm)
    rw [← hz, zero_add]
    apply mul_pos hδ
    exact (hP.2 x).lt_of_ne fun hn => hx
      ((Submodule.starProjection_eq_self_iff.mpr he).symm.trans ((quad_eq_zero_iff hP x).mp hn.symm))
  · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hδ.le (hP.2 x))

theorem extendKernel_inverse (hs : psd S) (hδ : 0 < δ) {x : V d}
    (hx : x ∈ LinearMap.range S.toLinearMap) :
    (extendKernel S δ).inverse x = dagger S x := by
  obtain ⟨y,rfl⟩ := hx
  change (extendKernel S δ).inverse (S y) = dagger S (S y)
  rw [dagger_apply hs.1]
  apply pd_injective (extendKernel_pd hs hδ)
  rw [apply_inverse (extendKernel_pd hs hδ), extendKernel_on_range _ (rangeProject_mem S _),
    apply_rangeProject hs.1]

theorem extendKernel_compressed (hs : psd S) (hδ : 0 < δ) :
    Compressed (extendKernel S δ) S (LinearMap.range S.toLinearMap) := by
  refine ⟨hs.1, fun x => ⟨x,rfl⟩,fun x => ?_⟩
  have hx : S x ∈ LinearMap.range S.toLinearMap := ⟨x,rfl⟩
  rw [extendKernel_inverse hs hδ hx, dagger_apply hs.1]
  exact Submodule.sub_starProjection_mem_orthogonal x

theorem extendKernel_strict (h : strictBound p D f S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ strictBound p D f (extendKernel S δ) := by
  obtain ⟨hs,R,M,hr,hm,hgap⟩ := h
  have ht : Tendsto (extendKernel S) (𝓝[>] (0:ℝ)) (𝓝 S) := by
    have hc : Continuous (extendKernel S) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [extendKernel] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hu : selfAdj (upper R f M) := by
    simpa using selfAdj_add hgap.1 hs.1
  have hh := eventually_pd hgap (tendsto_const_nhds.sub ht)
    (fun δ => selfAdj_sub hu (extendKernel_selfAdj hs.1 _))
  filter_upwards [hh, self_mem_nhdsWithin] with δ hg hδ
  exact ⟨hδ,pd_psd (extendKernel_pd hs hδ),R,M,hr,hm,hg⟩

theorem strict_extension (h : strictBound p D f S) :
    ∃ A, pd A ∧ strictBound p D f A ∧
      (∀ x ∈ LinearMap.range S.toLinearMap, A x = S x) ∧
      (∀ x ∈ LinearMap.range S.toLinearMap, A.inverse x = dagger S x) := by
  obtain ⟨δ,hδ,h'⟩ := (extendKernel_strict h).exists
  exact ⟨_,extendKernel_pd h.1 hδ,h',fun _ hx => extendKernel_on_range δ hx,
    fun _ hx => extendKernel_inverse h.1 hδ hx⟩

end Milton.P8
