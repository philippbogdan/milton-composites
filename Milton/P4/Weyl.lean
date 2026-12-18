import Milton.P4.Ordered

/-!
The three-dimensional min-max comparison. For the middle eigenvalue
use a vector perpendicular to the first axis of one frame and the last
axis of the other. No separation of eigenvalues is needed.
-/
noncomputable section
namespace Milton.P4.Patch

open Matrix
open scoped Matrix.Norms.Frobenius

variable {d e : Fin 3 → Vec} {g h : Vec}

theorem spectral_quadratic (d : Fin 3 → Vec) (g : Vec) (v : Vec) :
    v ⬝ᵥ (spectral d g *ᵥ v) = ∑ i, g i * (d i ⬝ᵥ v)^2 := by
  rw [spectral_repr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change (d i ⬝ᵥ v) * (g i * (d i ⬝ᵥ v)) = _
  ring

theorem Frame.sum_sq (hd : Frame d) (v : Vec) :
    v ⬝ᵥ v = ∑ i, (d i ⬝ᵥ v)^2 := by
  simpa only [spectral_identity hd, Matrix.one_mulVec, one_mul] using
    spectral_quadratic d (fun _ => 1) v

theorem lower_spectral (hd : Frame d) (g : Vec) (c : ℝ) :
    Lower (spectral d g) c ↔ ∀ i, c ≤ g i := by
  constructor
  · intro h i
    have hi := h (d i)
    rw [spectral_quadratic] at hi
    simpa [hd _ _, apply_ite] using hi
  · intro h v
    rw [spectral_quadratic, hd.sum_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

private theorem lower_bound (hd : Frame d) (hg : Monotone g) (i : Fin 3) (v : Vec)
    (hv : ∀ j, j < i → d j ⬝ᵥ v = 0) :
    g i * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spectral d g *ᵥ v) := by
  rw [hd.sum_sq, spectral_quadratic, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases lt_or_ge j i with h|h
  · simp [hv j h]
  exact mul_le_mul_of_nonneg_right (hg h) (sq_nonneg _)

private theorem upper_bound (hd : Frame d) (hg : Monotone g) (i : Fin 3) (v : Vec)
    (hv : ∀ j, i < j → d j ⬝ᵥ v = 0) :
    v ⬝ᵥ (spectral d g *ᵥ v) ≤ g i * (v ⬝ᵥ v) := by
  rw [hd.sum_sq, spectral_quadratic, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases lt_or_ge i j with h|h
  · simp [hv j h]
  exact mul_le_mul_of_nonneg_right (hg h) (sq_nonneg _)

private theorem test_vector (hd : Frame d) (he : Frame e) (i : Fin 3) :
    ∃ v : Vec, v ≠ 0 ∧ (∀ j, j < i → d j ⬝ᵥ v = 0) ∧
      ∀ j, i < j → e j ⬝ᵥ v = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · refine ⟨e 0, he.ne_zero _, fun j h => by omega, ?_⟩
    intro j hj
    exact (he j 0).trans (ite_eq_right (by omega))
  · have hex : ∃ v : Vec, v ≠ 0 ∧ d 0 ⬝ᵥ v = 0 ∧ e 2 ⬝ᵥ v = 0 := by
      by_cases h : e 2 ⬝ᵥ d 1 = 0
      · exact ⟨d 1, hd.ne_zero _, (hd _ _).trans (ite_eq_right (by decide)), h⟩
      let v := (e 2 ⬝ᵥ d 2) • d 1 - (e 2 ⬝ᵥ d 1) • d 2
      have hv : d 2 ⬝ᵥ v = -(e 2 ⬝ᵥ d 1) := by
        simp [v, dotProduct_sub, dotProduct_smul, hd _ _]
      refine ⟨v, ?_, ?_, ?_⟩
      · intro h0
        rw [h0,dotProduct_zero] at hv
        exact h (neg_eq_zero.mp hv.symm)
      · simp [v, dotProduct_sub, dotProduct_smul, hd _ _]
      · simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
    obtain ⟨v,hv,h0,h2⟩ := hex
    exact ⟨v,hv,fun j hj => (by rw [show j = 0 by omega]; exact h0),
      fun j hj => (by rw [show j = 2 by omega]; exact h2)⟩
  · refine ⟨d 2, hd.ne_zero _, ?_, fun j h => by omega⟩
    intro j hj
    exact (hd j 2).trans (ite_eq_right (by omega))

theorem weyl (hd : Frame d) (he : Frame e) (hg : Monotone g) (hh : Monotone h)
    (c : ℝ) (hBA : Lower (spectral e h - spectral d g) c) (i : Fin 3) :
    g i + c ≤ h i := by
  obtain ⟨v,hv,h1,h2⟩ := test_vector hd he i
  have hp : 0 < v ⬝ᵥ v := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨j,Finset.mem_univ j,mul_self_pos.mpr hj⟩
  have ha := lower_bound hd hg i v h1
  have hb := upper_bound he hh i v h2
  have hc := hBA v
  rw [Matrix.sub_mulVec, dotProduct_sub] at hc
  exact le_of_mul_le_mul_right (by linarith only [ha,hb,hc]) hp

theorem lower_neg_norm (A : Mat) : Lower A (-‖A‖) := by
  intro v
  have hn : ‖vecMulVec v v‖ = v ⬝ᵥ v := by
    have hsq : ‖vecMulVec v v‖^2 = (v ⬝ᵥ v)^2 := by
      rw [mnorm_sq]
      simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => by ring
    have hp : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith only [hsq,hp,norm_nonneg (vecMulVec v v)]
  have he : dot (vecMulVec v v) A = v ⬝ᵥ (A *ᵥ v) := by
    simp only [dot, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := abs_dot (vecMulVec v v) A
  rw [he,hn] at h
  linarith only [(neg_le_abs _).trans h]

end Milton.P4.Patch
