import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Linear solution operators for coercive forms restricted to a closed
space of fluctuations. The prescribed vector need not belong to that space. -/

noncomputable section
namespace Milton.Periodic

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solve simultaneously for every prescribed field. -/
theorem corrector_exists [CompleteSpace H] (G : Submodule ℝ H)
    (hG : IsClosed (G : Set H)) (A : H →L[ℝ] H)
    {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ) :
    ∃ R : H →L[ℝ] H, ∀ x, R x - x ∈ G ∧ A (R x) ∈ Gᗮ := by
  let : CompleteSpace G := hG.completeSpace_coe
  let B : G →L[ℝ] G →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (A.comp G.subtypeL) G.subtypeL
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun x => ?_⟩
    change c * ‖(x : H)‖ * ‖(x : H)‖ ≤ ⟪A x, (x : H)⟫_ℝ
    rw [mul_assoc, ← sq, real_inner_comm]
    exact hA x
  let U := hB.continuousLinearEquivOfBilin
  let C : H →L[ℝ] G := U.symm.toContinuousLinearMap.comp (G.orthogonalProjectionOnto.comp A)
  refine ⟨ContinuousLinearMap.id ℝ H - G.subtypeL.comp C, fun x => ?_⟩
  change x - (C x : H) - x ∈ G ∧ A (x - (C x : H)) ∈ Gᗮ
  constructor
  · rw [sub_right_comm, sub_self, zero_sub]
    exact G.neg_mem (C x).property
  · rw [Submodule.mem_orthogonal']
    intro y hy
    let v : G := ⟨y, hy⟩
    have he : U (C x) = G.orthogonalProjectionOnto (A x) := U.apply_symm_apply _
    have hxy := hB.continuousLinearEquivOfBilin_apply (C x) v
    change ⟪U (C x), v⟫_ℝ = ⟪A (C x), y⟫_ℝ at hxy
    rw [he, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at hxy
    rw [map_sub, inner_sub_left, sub_eq_zero]
    exact hxy

/-- A stationary field minimizes energy on its affine space. -/
theorem corrector_le {G : Submodule ℝ H} {A : H →L[ℝ] H}
    (hs : ∀ x y, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ)
    (hp : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    {x y : H} (hx : A x ∈ Gᗮ) (hy : y - x ∈ G) :
    ⟪x, A x⟫_ℝ ≤ ⟪y, A y⟫_ℝ := by
  have h₁ := (Submodule.mem_orthogonal G _).mp hx _ hy
  have h₂ := (Submodule.mem_orthogonal' G _).mp hx _ hy
  calc
    _ ≤ ⟪x, A x⟫_ℝ + ⟪y-x, A (y-x)⟫_ℝ := le_add_of_nonneg_right (hp _)
    _ = ⟪x + (y-x), A (x + (y-x))⟫_ℝ := by
      rw [map_add, inner_add_right, inner_add_left, inner_add_left, h₁, hs x (y-x), h₂,
        add_zero, zero_add]
    _ = _ := by rw [add_sub_cancel]

/-- Uniqueness is used to identify the solution of the complementary
problem without requiring equality of the two fluctuation spaces. -/
theorem corrector_unique {G : Submodule ℝ H} {A : H →L[ℝ] H}
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    {x y : H} (hx : A x ∈ Gᗮ) (hy : A y ∈ Gᗮ) (h : x - y ∈ G) : x = y := by
  by_contra hne
  have h₀ := (Submodule.mem_orthogonal G _).mp (Gᗮ.sub_mem hx hy) _ h
  exact (hp _ (sub_ne_zero.mpr hne)).ne' (by rw [map_sub]; exact h₀)

end Milton.Periodic
