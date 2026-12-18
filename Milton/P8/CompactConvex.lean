import Milton.P8.Convergence
import Milton.P8.Endpoints

/-!
Compactness uses only the affine trial and positivity. Convexity of the
test uses uniqueness of the positive root and affinity of its block
in the moment and the response.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {D T A B R M N : Tensor d} {f : ℝ}

theorem opNorm_le_of_quad (hA : psd A) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, quad A x ≤ C * ‖x‖^2) : ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC.le fun x => ?_
  have hq := hA.2 (C • x - A x)
  rw [quad_sub_vec hA.1, quad_smul_vec, v_inner_smul_left,
    hA.1 x (A x), real_inner_self_eq_norm_sq] at hq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
  apply le_of_mul_le_mul_left _ hC
  linarith only [hq,h (A x), mul_le_mul_of_nonneg_left (h x) (sq_nonneg C)]

theorem response_norm_le {c : Cell d} (hD : pd D) (hA : response c p D A) :
    ‖A‖ ≤ ‖D‖ + 1 := by
  apply opNorm_le_of_quad (response_psd hD hA) (add_pos_of_nonneg_of_pos (norm_nonneg D) one_pos)
  intro x
  have hf := frac_le_one c
  calc
    _ ≤ c.frac * quad D x := response_affine hA x
    _ ≤ quad D x := mul_le_of_le_one_left ((pd_psd hD).2 x) hf
    _ ≤ ‖D‖ * ‖x‖^2 := (le_abs_self _).trans (abs_quad_le_norm D x)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

private theorem compact_closure_of_bound {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (S : Set E) (C : ℝ) (h : ∀ x ∈ S, ‖x‖ ≤ C) :
    IsCompact (closure S) := by
  apply (isCompact_closedBall (0 : E) C).of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h x hx

theorem exactClosure_compact (p : Phase) (hD : pd D) (f : ℝ) :
    IsCompact (exactClosure p D f) := by
  let : ProperSpace (Tensor d) := FiniteDimensional.proper ℝ (Tensor d)
  refine compact_closure_of_bound (cellTensors p D f) (‖D‖+1) ?_
  rintro A ⟨c,_,hA⟩
  exact response_norm_le hD hA

theorem block_mix (hA : block R f M A) (hB : block R f N B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    block R f (a • M + b • N) (a • A + b • B) := by
  intro Z Y
  rw [quad_add,quad_smul,quad_smul,quad_add,quad_smul,quad_smul]
  have hq := add_nonneg (mul_nonneg ha (hA Z Y)) (mul_nonneg hb (hB Z Y))
  have hc := congrArg (· * (⟪Z,Z⟫_ℝ + 2 * Real.sqrt (1-f) * ⟪Z,Y⟫_ℝ +
    (1-f) * ⟪Y,Y⟫_ℝ)) he
  linarith only [hq, hc]

theorem test_convex (p : Phase) (D : Tensor d) (f : ℝ) :
    Convex ℝ {A | test p D f A} := by
  rintro A ⟨ha,R,M,hR,hM,hA⟩ B ⟨hb,S,N,hS,hN,hB⟩ a b h0 h1 he
  obtain rfl := root_unique hR hS
  exact ⟨psd_add (psd_smul h0 ha) (psd_smul h1 hb),_,_,hR,
    convex_convexHull ℝ _ hM hN h0 h1 he,block_mix hA hB h0 h1 he⟩

theorem exactClosure_convex (h : ∀ T, T ∈ exactClosure p D f ↔ test p D f T) :
    Convex ℝ (exactClosure p D f) := by
  rw [show exactClosure p D f = {T | test p D f T} from Set.ext h]
  exact test_convex p D f

end Milton.P8
