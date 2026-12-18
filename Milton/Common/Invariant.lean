import Milton.Common.Diagonal
import Milton.Common.Isotropic
import Milton.P8.Tensor

/-!
An invariant elastic tensor has one spherical and one deviatoric
eigenvalue. Diagonalize the load by a proper rotation. On diagonal
loads the bilinear form has constant diagonal and constant off-diagonal
coefficients by the permutation action.
-/
noncomputable section
namespace Milton.Bounds
open Milton.Elastic Milton.P8
open scoped InnerProductSpace

variable {d : ℕ} {C : Tensor d}

/-- Unit normal strain in one coordinate direction. -/
def normalLoad (i : Fin d) : V d := diagV (fun j => if i = j then 1 else 0)

@[simp] theorem trace_normalLoad (i : Fin d) : trace (normalLoad i) = 1 := by
  simp [normalLoad]

theorem normalLoad_ortho (i j : Fin d) :
    ⟪normalLoad i, normalLoad j⟫_ℝ = if i = j then 1 else 0 := by
  rw [normalLoad, normalLoad, inner_diagV]
  simp

theorem diagV_sum (x : X d) :
    diagV x = ∑ i, x i • normalLoad i := by
  let L : V d →ₗ[ℝ] Mat d :=
    { toFun := mat, map_add' := mat_add, map_smul' := mat_smul }
  apply mat_injective
  change mat (diagV x) = L _
  rw [map_sum]
  simp only [map_smul, show (fun F => L F) = mat from rfl]
  ext i j
  simp [normalLoad, Matrix.sum_apply, Matrix.diagonal_apply, mul_ite]

theorem perm_normalLoad (hd : 0 < d) (π : Equiv.Perm (Fin d)) :
    ∃ R : Mat d, rotation R ∧ ∀ i, pullback R (normalLoad (π i)) = normalLoad i := by
  obtain ⟨R,hR,he⟩ := rotation_perm hd π
  refine ⟨R,hR,fun i => ?_⟩
  rw [normalLoad, he, normalLoad]
  congr 1
  funext k
  simp

private theorem map_two_indices {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ π : Equiv.Perm (Fin d), π i = k ∧ π j = l := by
  let σ := Equiv.swap i k
  have hs : σ i = k := Equiv.swap_apply_left ..
  have hn : k ≠ σ j := by rw [← hs]; exact σ.injective.ne hij
  refine ⟨σ.trans (Equiv.swap (σ j) l), ?_, ?_⟩
  · rw [Equiv.trans_apply, hs, Equiv.swap_apply_of_ne_of_ne hn hkl]
  · exact Equiv.swap_apply_left ..

theorem eq_on_diagonal {D : Tensor d}
    (h : ∀ i j : Fin d,
      ⟪normalLoad i, C (normalLoad j)⟫_ℝ = ⟪normalLoad i, D (normalLoad j)⟫_ℝ)
    (x : X d) : quad C (diagV x) = quad D (diagV x) := by
  simp only [quad, diagV_sum, sum_inner, map_sum, inner_sum, map_smul,
    v_inner_smul_right, v_inner_smul_left, h]

theorem isotropic_of_rotation (hd : 2 ≤ d) (hc : selfAdj C)
    (h : ∀ (R : Mat d) (hR : rotation R), turn R hR C = C) :
    ∃ K M, isotropic C K M := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let a := ⟪normalLoad i, C (normalLoad i)⟫_ℝ
  let b := ⟪normalLoad i, C (normalLoad j)⟫_ℝ
  let M := (a-b)/2
  let K := b + 2*M/d
  have hd0 : 0 < d := by omega
  have hp (π : Equiv.Perm (Fin d)) (u v : Fin d) :
      ⟪normalLoad (π u), C (normalLoad (π v))⟫_ℝ =
        ⟪normalLoad u, C (normalLoad v)⟫_ℝ := by
    obtain ⟨R,hR,hload⟩ := perm_normalLoad hd0 π
    have he := turn_inner hR C (normalLoad (π u)) (normalLoad (π v))
    rwa [h R hR, hload, hload] at he
  have hdiag (k l : Fin d) : ⟪normalLoad k, C (normalLoad l)⟫_ℝ =
      ⟪normalLoad k, iso d K M (normalLoad l)⟫_ℝ := by
    rw [iso_apply, inner_add_right, v_inner_smul_right, v_inner_smul_right,
      inner_eye, trace_normalLoad, trace_normalLoad, normalLoad_ortho]
    by_cases hkl : k = l
    · subst l
      have ha : ⟪normalLoad k, C (normalLoad k)⟫_ℝ = a := by
        simpa only [Equiv.swap_apply_left] using hp (Equiv.swap i k) i i
      rw [ha, ite_eq_left rfl]
      unfold K M
      ring
    · obtain ⟨π,h₁,h₂⟩ := map_two_indices hij hkl
      have hb : ⟪normalLoad k, C (normalLoad l)⟫_ℝ = b := by
        simpa only [h₁,h₂] using hp π i j
      rw [hb, ite_eq_right hkl]
      unfold K
      ring
  refine ⟨K,M,hc,fun F => ?_⟩
  obtain ⟨R,hR,x,hx⟩ := rotation_diagonal hd0 F
  have hq := quad_turn hR C F
  rw [h R hR, hx, eq_on_diagonal hdiag, (iso_isotropic d K M).2, ← hx,
    hR.inner_pullback, hR.trace_pullback] at hq
  exact hq

end Milton.Bounds
