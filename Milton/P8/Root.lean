import Milton.P8.Tensor
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Spectral decomposition on V and existence of the positive square root.
The graph used in the target is inhabited and single-valued. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace
variable {d n : ℕ} {A B R S : Tensor d}

theorem selfAdj_symmetric (h : selfAdj A) : A.toLinearMap.IsSymmetric :=
  fun x y => (h x y).symm

theorem tensor_ext_basis (b : OrthonormalBasis (Fin n) ℝ (V d))
    (h : ∀ i, A (b i) = B (b i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← b.sum_repr x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, h]

theorem rankOne_apply (x y z : V d) :
    InnerProductSpace.rankOne ℝ x y z = ⟪y,z⟫_ℝ • x :=
  InnerProductSpace.rankOne_apply x y z

theorem rankOne_psd (x : V d) : psd (InnerProductSpace.rankOne ℝ x x) := by
  constructor
  · intro y z
    rw [rankOne_apply, rankOne_apply, v_inner_smul_left, v_inner_smul_right,
      real_inner_comm y x, mul_comm]
  · intro y
    rw [quad, rankOne_apply, v_inner_smul_right, real_inner_comm y x]
    exact mul_self_nonneg _

theorem sum_psd {ι : Type*} (s : Finset ι) (f : ι → Tensor d)
    (h : ∀ i ∈ s, psd (f i)) : psd (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (psd_zero (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact psd_add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def spectral (b : OrthonormalBasis (Fin n) ℝ (V d)) (a : Fin n → ℝ) : Tensor d :=
  ∑ i, a i • InnerProductSpace.rankOne ℝ (b i) (b i)

theorem spectral_psd (b : OrthonormalBasis (Fin n) ℝ (V d)) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) : psd (spectral b a) :=
  sum_psd _ _ fun i _ => psd_smul (ha i) (rankOne_psd (b i))

theorem spectral_apply (b : OrthonormalBasis (Fin n) ℝ (V d)) (a : Fin n → ℝ)
    (j : Fin n) : spectral b a (b j) = a j • b j := by
  unfold spectral
  rw [sum_apply, Finset.sum_eq_single j]
  · rw [smul_apply, rankOne_apply, (orthonormal_iff_ite.mp b.orthonormal) j j,
      ite_eq_left rfl, one_smul]
  · intro i _ hij
    rw [smul_apply, rankOne_apply, (orthonormal_iff_ite.mp b.orthonormal) i j,
      ite_eq_right hij, zero_smul, smul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ _))

theorem exists_eigenbasis (ha : selfAdj A) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ (V d)) (a : Fin n → ℝ),
      ∀ i, A (b i) = a i • b i := by
  let h := selfAdj_symmetric ha
  refine ⟨Module.finrank ℝ (V d), h.eigenvectorBasis rfl, h.eigenvalues rfl, ?_⟩
  intro i
  exact h.apply_eigenvectorBasis rfl i

theorem eigenvalue_pos (ha : pd A) {x : V d} (hx : x ≠ 0) {a : ℝ}
    (he : A x = a • x) : 0 < a := by
  have h := ha.2 x hx
  rw [quad, he, v_inner_smul_right] at h
  exact pos_of_mul_pos_left h real_inner_self_nonneg

theorem spectral_decomposition (ha : psd A) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ (V d)) (a : Fin n → ℝ),
      (∀ i, 0 ≤ a i) ∧ spectral b a = A := by
  obtain ⟨n,b,a,he⟩ := exists_eigenbasis ha.1
  refine ⟨n,b,a, ?_, tensor_ext_basis b (fun i => (spectral_apply b a i).trans (he i).symm)⟩
  intro i
  have h := ha.2 (b i)
  rw [quad, he, v_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_left h (real_inner_self_pos.mpr (b.orthonormal.ne_zero i))

theorem root_exists (ha : pd A) : ∃ R, root A R := by
  obtain ⟨n,b,a,he⟩ := exists_eigenbasis ha.1
  let R := spectral b (fun i => Real.sqrt (a i))
  have hR : psd R := spectral_psd _ _ fun i => Real.sqrt_nonneg _
  have sq : R.comp R = A := by
    apply tensor_ext_basis b
    intro i
    have hpos := eigenvalue_pos ha (b.orthonormal.ne_zero i) (he i)
    unfold R
    rw [ContinuousLinearMap.comp_apply, spectral_apply, map_smul, spectral_apply,
      smul_smul, Real.mul_self_sqrt hpos.le, he]
  have hsq (x) : R (R x) = A x := by
    change R.comp R x = A x
    rw [sq]
  refine ⟨R, ⟨hR.1, ?_⟩, hsq⟩
  intro x hx
  apply (hR.2 x).lt_of_ne
  intro hz
  have hr := (quad_eq_zero_iff hR x).mp hz.symm
  apply hx
  apply pd_injective ha
  rw [← hsq, hr, map_zero, map_zero]

theorem root_unique (hR : root A R) (hS : root A S) : R = S := by
  obtain ⟨n,b,a,he⟩ := exists_eigenbasis hR.1.1
  apply tensor_ext_basis b
  intro i
  have hpos := eigenvalue_pos hR.1 (b.orthonormal.ne_zero i) (he i)
  let I := ContinuousLinearMap.id ℝ (V d)
  have h : pd (S + a i • I) :=
    psd_add_pd (pd_psd hS.1) (pd_smul hpos pd_id)
  apply pd_injective h
  have h2 : S (S (b i)) = R (R (b i)) :=
    (hS.2 (b i)).trans (hR.2 (b i)).symm
  change S (R (b i)) + a i • R (b i) = S (S (b i)) + a i • S (b i)
  rw [h2, he, map_smul, map_smul, he, add_comm]

end Milton.P8
