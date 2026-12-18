import Milton.P8.Stationary
import Milton.P8.Convergence

/-!
A two-phase layer operator. On the jump subspace we invert the
compression of (1-t)A+tB. Adding the complementary projection extends
that inverse problem to the whole space. Only the jump compression
needs to be positive definite, even at the endpoints.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {A B C : Tensor d} {t : ℝ} {K : Submodule ℝ (V d)}

def padded (K : Submodule ℝ (V d)) (C : Tensor d) : Tensor d :=
  K.starProjection.comp (C.comp K.starProjection) + Kᗮ.starProjection

theorem padded_apply (K : Submodule ℝ (V d)) (C : Tensor d) (x : V d) :
    padded K C x = K.starProjection (C (K.starProjection x)) + Kᗮ.starProjection x :=
  rfl

theorem padded_pd (hC : selfAdj C) (h : ∀ x ∈ K, x ≠ 0 → 0 < quad C x) :
    pd (padded K C) := by
  have hp := (projection_psd K).1
  have hq := projection_psd Kᗮ
  constructor
  · apply selfAdj_add _ hq.1
    intro x y
    change ⟪x, K.starProjection (C (K.starProjection y))⟫_ℝ =
      ⟪K.starProjection (C (K.starProjection x)), y⟫_ℝ
    rw [hp, hC, hp]
  · intro x hx
    have he : quad (padded K C) x = quad C (K.starProjection x) +
        quad Kᗮ.starProjection x := by
      rw [quad, padded_apply, inner_add_right, hp]
      rfl
    rw [he]
    by_cases hz : K.starProjection x = 0
    · have hx' := (K.starProjection_apply_eq_zero_iff).mp hz
      rw [hz, quad_at_zero, zero_add, quad, Submodule.starProjection_eq_self_iff.mpr hx',
        real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx)
    · exact add_pos_of_pos_of_nonneg (h _ (K.starProjection_apply_mem x) hz) (hq.2 x)

theorem padded_projection (hp : pd (padded K C)) (x : V d) :
    K.starProjection (C (K.starProjection ((padded K C).inverse (K.starProjection x)))) =
      K.starProjection x := by
  have h := congrArg K.starProjection (apply_inverse hp (K.starProjection x))
  rw [padded_apply, map_add,
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _),
    (K.starProjection_apply_eq_zero_iff).mpr (Kᗮ.starProjection_apply_mem _),
    add_zero, Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)] at h
  exact h

def jumpMatrix (K : Submodule ℝ (V d)) (A B : Tensor d) (t : ℝ) : Tensor d :=
  padded K ((1-t) • A + t • B)

def layerJump (K : Submodule ℝ (V d)) (A B : Tensor d) (t : ℝ) : Tensor d :=
  K.starProjection.comp ((jumpMatrix K A B t).inverse.comp (K.starProjection.comp (B-A)))

def mix (K : Submodule ℝ (V d)) (A B : Tensor d) (t : ℝ) : Tensor d :=
  let J := layerJump K A B t
  let I := ContinuousLinearMap.id ℝ (V d)
  t • A.comp (I + (1-t) • J) + (1-t) • B.comp (I - t • J)

theorem layerJump_apply (K : Submodule ℝ (V d)) (A B : Tensor d) (t : ℝ) (F : V d) :
    layerJump K A B t F = K.starProjection
      ((jumpMatrix K A B t).inverse (K.starProjection (B F - A F))) :=
  rfl

theorem mix_apply (K : Submodule ℝ (V d)) (A B : Tensor d) (t : ℝ) (F : V d) :
    mix K A B t F = t • A (F + (1-t) • layerJump K A B t F) +
      (1-t) • B (F - t • layerJump K A B t F) :=
  rfl

theorem mix_zero (K : Submodule ℝ (V d)) (A B : Tensor d) : mix K A B 0 = B := by
  apply ContinuousLinearMap.ext
  intro F
  simp [mix_apply]

theorem mix_one (K : Submodule ℝ (V d)) (A B : Tensor d) : mix K A B 1 = A := by
  apply ContinuousLinearMap.ext
  intro F
  simp [mix_apply]

theorem mix_stationary (hp : pd (jumpMatrix K A B t)) (F : V d) :
    layerStationary K A B (mix K A B t) t F (layerJump K A B t F) := by
  refine ⟨K.starProjection_apply_mem _,?_,(mix_apply K A B t F).symm⟩
  have he : K.starProjection (((1-t) • A + t • B) (layerJump K A B t F)) =
      K.starProjection (B F - A F) :=
    padded_projection (K := K) (C := (1-t) • A + t • B) hp _
  rw [add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, map_sub] at he
  rw [← K.starProjection_apply_eq_zero_iff, map_sub, map_add, map_sub,
    map_smul, map_smul, map_add, map_sub, map_smul, map_smul]
  rw [sub_eq_zero]
  rw [eq_sub_iff_add_eq] at he
  rw [eq_sub_iff_add_eq, ← he]
  abel

theorem stationary_selfAdj (hA : selfAdj A) (hB : selfAdj B)
    (h : ∀ F, ∃ j, layerStationary K A B C t F j) : selfAdj C := by
  intro F G
  obtain ⟨j,hj⟩ := h F
  obtain ⟨k,hk⟩ := h G
  rw [← hk.work F j hj.1, real_inner_comm G (C F), ← hj.work G k hk.1]
  rw [mixed_comm hA, mixed_comm hB]

theorem mix_selfAdj (hA : selfAdj A) (hB : selfAdj B) (hp : pd (jumpMatrix K A B t)) :
    selfAdj (mix K A B t) :=
  stationary_selfAdj hA hB (fun F => ⟨_,mix_stationary hp F⟩)

theorem mix_ideal {U : Tensor d} (hA : psd A) (hB : psd B)
    (hp : pd (jumpMatrix K A B t)) (ht : 0 < t) (ht1 : t < 1) (hU : selfAdj U)
    (h : ∀ F, IsLeast {r | ∃ j ∈ K, r =
      t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j)} (quad U F)) :
    mix K A B t = U := by
  apply tensor_ext (mix_selfAdj hA.1 hB.1 hp) hU
  intro F
  exact ((mix_stationary hp F).minimum hA hB ht.le ht1.le).unique (h F)

end Milton.P8
