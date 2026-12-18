import Milton.P4.Polynomial
import Milton.P4.Coordinates

/-!
# Derivative and matrix bounds for the local polynomial fields

The domain carries the supremum norm. The gradient bound uses the
operator norm of the Fréchet derivative. Matrix and Hessian bounds use
the Frobenius norm in the same frame as the local mixtures.
-/

noncomputable section
namespace Milton.P4.Patch.Vanish
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {f : Poly}

theorem gradBound (hf : Vanish n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (x : Vec), |δ| + ‖x‖ ≤ 1 →
      ‖fderiv ℝ (f δ) x‖ ≤ C * (|δ| + ‖x‖)^(n-1) := by
  choose C hc hC using fun i => (hf.deriv i).bound
  refine ⟨∑ i, C i, Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty, ?_⟩
  intro δ x hx
  have hsum : 0 < ∑ i, C i := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro y
  have hy : y = ∑ i : Fin 3, y i • (Pi.single i (1:ℝ) : Vec) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hy,map_sum]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  have hi : ‖fderiv ℝ (f δ) x (Pi.single i 1)‖ ≤ C i * (|δ| + ‖x‖)^(n-1) := by
    rw [Real.norm_eq_abs]
    exact hC i δ x hx
  have hci := hc i
  exact mul_le_mul hi (norm_le_pi_norm y i) (norm_nonneg _) (by positivity)

theorem matrixBound {A : ℝ → Vec → Mat} (hA : ∀ i j, Vanish n (fun δ x => A δ x i j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (x : Vec), |δ| + ‖x‖ ≤ 1 →
      ‖A δ x‖ ≤ C * (|δ| + ‖x‖)^n := by
  choose C hc hC using fun i j => (hA i j).bound
  let D := ∑ i, ∑ j, C i j
  have hd : 0 < D :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hc i j)
      Finset.univ_nonempty) Finset.univ_nonempty
  have hle (i j : Fin 3) : C i j ≤ D := by
    refine le_trans (b:=∑ k, C i k) ?_ ?_
    · exact Finset.single_le_sum (fun k _ => (hc i k).le) (Finset.mem_univ j)
    · exact Finset.single_le_sum (f:=fun l => ∑ k, C l k)
        (fun l _ => Finset.sum_nonneg fun k _ => (hc l k).le) (Finset.mem_univ i)
  refine ⟨3*D,by positivity,?_⟩
  intro δ x hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mnorm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (D * (|δ| + ‖x‖)^n)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [Real.norm_eq_abs]
      exact (hC i j δ x hx).trans (mul_le_mul_of_nonneg_right (hle i j) (by positivity))
    _ = _ := by rw [Fin.sum_univ_three,Fin.sum_univ_three]; ring

theorem hessBound (hf : Vanish n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (x : Vec), |δ| + ‖x‖ ≤ 1 →
      ‖Potential.hess (f δ) x‖ ≤ C * (|δ| + ‖x‖)^(n-2) := by
  apply matrixBound (A:=fun δ x => Potential.hess (f δ) x)
  intro i j
  exact (hf.deriv j).deriv i

end Milton.P4.Patch.Vanish
