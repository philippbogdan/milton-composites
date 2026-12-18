import Milton.Common.TreeExpansion
import Milton.P2.Phase
import Mathlib.LinearAlgebra.BilinearMap

/-!
Cubic power on any finite laminate with the prescribed two coupled phases.
The two potentials select different direction multipliers at the same M.
-/
noncomputable section
namespace Milton.P2
open Milton.Planar Milton.Transport Milton.Transport.Tree

def base (M : ℝ) : Form 2 2 :=
  LinearMap.mk₂ ℝ (fun X Y : Transport.X 2 2 =>
    X 0 0 * Y 0 0 + M * X 0 1 * Y 0 1 + M * X 1 0 * Y 1 0 + X 1 1 * Y 1 1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def swap : Form 2 2 :=
  LinearMap.mk₂ ℝ (fun X Y : Transport.X 2 2 => X 0 0 * Y 1 1 + X 1 1 * Y 0 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem base_symm (M : ℝ) (X Y : Transport.X 2 2) :
    base M X Y = base M Y X := by
  simp only [base, LinearMap.mk₂_apply]
  ring

theorem swap_symm (X Y : Transport.X 2 2) : swap X Y = swap Y X := by
  simp only [swap, LinearMap.mk₂_apply]
  ring

theorem phase_split (M : ℝ) (i : Bool) (F : X 2 2) :
    phase M i F = base M F F + t * (if i then 1 else 0) * swap F F := by
  cases i <;> simp [phase, base, swap] <;> ring

theorem phase_young {M : ℝ} (hM : 1 ≤ M) (i : Bool) (D H : X 2 2) :
    0 ≤ phase M i D - 2 * (if i then 1 else 0) * swap H D + 2 * base M H H := by
  have h₀ := phase_half hM i D
  have h₁ := mul_nonneg (zero_le_one.trans hM) (sq_nonneg (H 0 1))
  have h₂ := mul_nonneg (zero_le_one.trans hM) (sq_nonneg (H 1 0))
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true, base, swap,
    LinearMap.mk₂_apply] at * <;>
    linarith only [h₀,h₁,h₂, sq_nonneg (D 0 0 - 2*H 1 1), sq_nonneg (D 1 1 - 2*H 0 0),
      sq_nonneg (D 0 0),sq_nonneg (D 0 1),sq_nonneg (D 1 0),sq_nonneg (D 1 1),
      sq_nonneg (H 0 0),sq_nonneg (H 1 1)]

def p (M : ℝ) (n : Fin 2 → ℝ) : ℝ := n 0 ^ 2 / (n 0 ^ 2 + M * n 1 ^ 2)
def r (M : ℝ) (n : Fin 2 → ℝ) : ℝ := n 1 ^ 2 / (M * n 0 ^ 2 + n 1 ^ 2)

theorem denom_pos {M : ℝ} (hM : 1 ≤ M) (n : Fin 2 → ℝ) (hn : (∑ i, n i ^ 2) = 1) :
    0 < n 0 ^ 2 + M * n 1 ^ 2 ∧ 0 < M * n 0 ^ 2 + n 1 ^ 2 := by
  rw [Fin.sum_univ_two] at hn
  constructor <;> linarith only [hn, mul_le_mul_of_nonneg_right hM (sq_nonneg (n 0)),
    mul_le_mul_of_nonneg_right hM (sq_nonneg (n 1))]

theorem selectors {M : ℝ} (hM : 1 ≤ M) (n : Fin 2 → ℝ) (hn : (∑ i, n i ^ 2) = 1) :
    0 ≤ p M n ∧ 0 ≤ r M n ∧ p M n + r M n ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := denom_pos hM n hn
  refine ⟨div_nonneg (sq_nonneg _) h₁.le, div_nonneg (sq_nonneg _) h₂.le, ?_⟩
  have hp : p M n ≤ n 0 ^ 2 := by
    apply (div_le_iff₀ h₁).mpr
    apply le_mul_of_one_le_right (sq_nonneg _)
    rw [Fin.sum_univ_two] at hn
    linarith only [hn, mul_le_mul_of_nonneg_right hM (sq_nonneg (n 1))]
  have hr : r M n ≤ n 1 ^ 2 := by
    apply (div_le_iff₀ h₂).mpr
    apply le_mul_of_one_le_right (sq_nonneg _)
    rw [Fin.sum_univ_two] at hn
    linarith only [hn, mul_le_mul_of_nonneg_right hM (sq_nonneg (n 0))]
  rw [Fin.sum_univ_two] at hn
  exact (add_le_add hp hr).trans hn.le

def jump (M x y : ℝ) (n : Fin 2 → ℝ) : X 2 2 :=
  rankOne n ![y * n 0 / (n 0 ^ 2 + M * n 1 ^ 2), x * n 1 / (M * n 0 ^ 2 + n 1 ^ 2)]

theorem jump_eq {M : ℝ} (hM : 1 ≤ M) (x y : ℝ) (n : Fin 2 → ℝ)
    (hn : (∑ i, n i ^ 2) = 1) (c : Fin 2 → ℝ) :
    base M (jump M x y n) (rankOne n c) = swap (active x y) (rankOne n c) := by
  obtain ⟨h₁,h₂⟩ := denom_pos hM n hn
  simp [base, swap, jump, active, rankOne]
  linear_combination (c 0) * div_mul_cancel₀ (y * n 0) h₁.ne' +
    (c 1) * div_mul_cancel₀ (x * n 1) h₂.ne'

theorem corrector_active (T : Tree 2) (M x y : ℝ) (i : T.Leaf) :
    T.corrector (jump M x y) i 0 0 = y * T.tr (p M) i ∧
    T.corrector (jump M x y) i 1 1 = x * T.tr (r M) i := by
  have he : (fun n => jump M x y n 0 0) = fun n => y * p M n := by
    funext n
    simp [jump, rankOne, p]
    ring
  have he' : (fun n => jump M x y n 1 1) = fun n => x * r M n := by
    funext n
    simp [jump, rankOne, r]
    ring
  rw [corrector_apply, corrector_apply, he, he', tr_smul, tr_smul]
  exact ⟨rfl,rfl⟩

theorem moments (T : Tree 2) (M x y : ℝ) :
    let H := T.corrector (jump M x y)
    T.avg (fun i => T.chi i * swap (active x y) (H i)) =
      y^2 * T.mu (p M) + x^2 * T.mu (r M) ∧
    T.avg (fun i => T.chi i * swap (H i) (H i)) = 2*x*y * T.K (p M) (r M) := by
  dsimp only
  constructor
  · unfold mu
    rw [← avg_smul, ← avg_smul, ← avg_add]
    congr 1
    funext i
    obtain ⟨h₁,h₂⟩ := corrector_active T M x y i
    simp [swap, active, h₁,h₂]
    ring
  · unfold K
    rw [← avg_smul]
    congr 1
    funext i
    obtain ⟨h₁,h₂⟩ := corrector_active T M x y i
    simp [swap, h₁,h₂]
    ring

def cubic (f P R K x y : ℝ) : ℝ :=
  x^2 + y^2 + t * f * (2*x*y) - t^2 * (y^2 * P + x^2 * R) + t^3 * (2*x*y * K)

theorem coupled_expansion {M : ℝ} (hM : 1 ≤ M) {T : Tree 2} (hT : T.Valid) (x y : ℝ) :
    let P := T.mu (p M)
    let R := T.mu (r M)
    let C := cubic T.frac P R (T.K (p M) (r M)) x y
    C - 2*t^4*(y^2*P + x^2*R) ≤ treePower T (phase M) (active x y) ∧
      treePower T (phase M) (active x y) ≤ C := by
  have h := power_expansion hT (active x y) (jump M x y)
    (fun _ _ => ⟨_,rfl⟩) (jump_eq hM x y) (base_symm M) swap_symm (phase_split M)
    (phase_young hM)
  have h₁ : base M (active x y) (active x y) = x^2 + y^2 := by
    simp [base, active]
    ring
  have h₂ : swap (active x y) (active x y) = 2*x*y := by
    simp [swap, active]
    ring
  obtain ⟨h₃,h₄⟩ := moments T M x y
  dsimp only at h
  rw [h₁,h₂,h₃,h₄] at h
  exact h

end Milton.P2
