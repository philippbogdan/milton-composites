import Milton.P14.Parseval
import Milton.P8.Moments

/-!
The direction projector has one fixed rank and one fixed hydrostatic
diagonal entry. Compute the rank in the prescribed complete load basis.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.P8 Module
open scoped InnerProductSpace

variable {d : ℕ} {n : X d} {R : Tensor d}

def jumpMap (n : X d) : X d →ₗ[ℝ] V d where
  toFun a := sym (fun i j => a i * n j)
  map_add' := by
    intro a b
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨i,j⟩
    change ((a i + b i) * n j + (a j + b j) * n i) / 2 =
      (a i * n j + a j * n i)/2 + (b i * n j + b j * n i)/2
    ring
  map_smul' := by
    intro r a
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨i,j⟩
    change (r*a i * n j + r*a j * n i) / 2 = r*((a i * n j + a j * n i)/2)
    ring

theorem jumpMap_apply (a n : X d) (i j : Fin d) :
    (jumpMap n a).val (i,j) = (a i * n j + n i * a j)/2 := by
  change (a i * n j + a j * n i)/2 = _
  rw [mul_comm (a j)]

theorem range_jumpMap (n : X d) : LinearMap.range (jumpMap n) = strainJump n := by
  ext F
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,jumpMap_apply a n⟩
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact (jumpMap_apply a n i j).trans (h i j).symm

theorem jumpMap_injective (hn : n ≠ 0) : Function.Injective (jumpMap n) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change n i ≠ 0 at hi
  intro a b h
  have e (j) : a i * n j + n i * a j = b i * n j + n i * b j := by
    have he := congrArg (fun F : V d => F.val (i,j)) h
    dsimp only at he
    rw [jumpMap_apply,jumpMap_apply] at he
    linarith
  have eq : a i = b i := by
    apply mul_left_cancel₀ hi
    linarith [e i]
  ext j
  apply mul_left_cancel₀ hi
  rw [eq] at e
  exact add_left_cancel (e j)

theorem finrank_map_jump (hR : pd R) (hn : n ≠ 0) :
    finrank ℝ ((strainJump n).map R.toLinearMap) = d := by
  have hi : Function.Injective (R.toLinearMap.comp (jumpMap n)) :=
    (pd_injective hR).comp (jumpMap_injective hn)
  rw [← range_jumpMap, ← LinearMap.range_comp, LinearMap.finrank_range_of_inj hi,
    finrank_pi, Fintype.card_fin]

theorem loads_projection (B : Loads d) (K : Submodule ℝ (V d)) :
    quad K.starProjection (hydro d) + (∑ i, quad K.starProjection (B.dev i)) =
      finrank ℝ K := by
  let b := stdOrthonormalBasis ℝ K
  have h (F : V d) :
      quad K.starProjection F = ∑ i, ⟪F,(b i).val⟫_ℝ^2 := by
    have hc (i) : b.repr (K.orthogonalProjectionOnto F) i = ⟪F,(b i).val⟫_ℝ := by
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm (K.orthogonalProjectionOnto F) (b i),
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hp := congrArg (fun a : K => a.val) (b.sum_repr (K.orthogonalProjectionOnto F))
    simp only [Submodule.coe_sum, Submodule.coe_smul, hc] at hp
    change ⟪F,(K.orthogonalProjectionOnto F).val⟫_ℝ = _
    rw [← hp, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [tensor_inner_smul_right, sq]
  have hu (i) : ⟪(b i).val,(b i).val⟫_ℝ = 1 := by
    change ⟪b i,b i⟫_ℝ = 1
    simp
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp_rw [← loads_sq B, hu]
  simp

end Milton.P14
