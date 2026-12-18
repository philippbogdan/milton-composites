import Milton.Common.TreeExpansion
import Milton.P5.Probe
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Fin

/-!
For the rank-one real tests on a finite laminate, an elementary trial
through first order controls the cubic remainder at every depth.
-/
noncomputable section
namespace Milton.P5
open Milton.Transport Milton.Transport.Tree

namespace Trial

def A (s : ℝ) : Form 2 1 :=
  LinearMap.mk₂ ℝ (fun X Y : Transport.X 2 1 =>
    X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + s * (X 0 0 * Y 0 1 + X 0 1 * Y 0 0))
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def test (v : V) : X 2 1 →ₗ[ℝ] ℝ where
  toFun F := v 0 * F 0 0 + v 1 * F 0 1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def B (v : V) : Form 2 1 :=
  LinearMap.mk₂ ℝ (fun X Y : Transport.X 2 1 => test v X * test v Y)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

theorem A_symm (s : ℝ) (F G : X 2 1) : A s F G = A s G F := by
  simp only [A, LinearMap.mk₂_apply]
  ring

theorem B_symm (v : V) (F G : X 2 1) : B v F G = B v G F :=
  mul_comm _ _

theorem A_eq (s : ℝ) (F : X 2 1) : A s F F = shear s (F 0) := by
  simp only [A, LinearMap.mk₂_apply, shear]
  ring

theorem B_eq (v : V) (F G : X 2 1) : B v F G = test v F * test v G := rfl

theorem split (s t : ℝ) (v : V) (i : Bool) (F : X 2 1) :
    probe s t v i F = A s F F + t * (if i then 1 else 0) * B v F F := by
  cases i <;> simp [probe, A_eq, B_eq, test, pow_two]

theorem shear_lower {s : ℝ} (hs : 0 < s) (hs2 : s < 1/2) (w : V) :
    (w 0 ^ 2 + w 1 ^ 2) / 2 ≤ shear s w := by
  unfold shear
  linarith only [mul_nonneg hs.le (sq_nonneg (w 0 + w 1)),
    mul_nonneg (sub_nonneg.mpr hs2.le) (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))]

theorem dot_bound {v : V} (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 2) (w : V) :
    (v 0 * w 0 + v 1 * w 1)^2 ≤ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
  linarith only [sq_nonneg (v 0 * w 1 - v 1 * w 0), mul_le_mul_of_nonneg_right hv
    (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))]

theorem test_bound {s : ℝ} {v : V} (hs : 0 < s) (hs2 : s < 1/2)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 2) (F : X 2 1) :
    (test v F)^2 ≤ 4 * A s F F := by
  rw [A_eq]
  change (v 0 * F 0 0 + v 1 * F 0 1)^2 ≤ _
  linarith only [dot_bound hv (F 0), shear_lower hs hs2 (F 0)]

theorem young {s t : ℝ} {v : V} (hs : 0 < s) (hs2 : s < 1/2) (ht : 0 < t)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 2) (i : Bool) (D H : X 2 1) :
    0 ≤ probe s t v i D - 2 * (if i then 1 else 0) * B v H D + 16 * A s H H := by
  rw [split, B_eq, B_eq]
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [test_bound hs hs2 hv D, test_bound hs hs2 hv H,
      sq_nonneg (test v D - 4 * test v H), mul_nonneg ht.le (sq_nonneg (test v D)),
      sq_nonneg (test v D), sq_nonneg (test v H)]

def jump (s : ℝ) (v n : V) : X 2 1 :=
  rankOne n (fun _ => (v 0 * n 0 + v 1 * n 1) / (1 + s * q n))

theorem denom_lower {s : ℝ} (hs : 0 < s) (hs2 : s < 1/2) (n : V)
    (hn : (∑ i, n i ^ 2) = 1) : 1/2 ≤ 1 + s * q n := by
  rw [Fin.sum_univ_two] at hn
  have h := shear_lower hs hs2 n
  rw [hn, shear, hn] at h
  unfold q
  linarith only [h]

theorem m_le {s : ℝ} {v : V} (hs : 0 < s) (hs2 : s < 1/2)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 2) (n : V) (hn : (∑ i, n i ^ 2) = 1) : m s v n ≤ 4 := by
  have hd := denom_lower hs hs2 n hn
  rw [Fin.sum_univ_two] at hn
  apply (div_le_iff₀ (by linarith : 0 < 1 + s*q n)).mpr
  linarith only [hd, hn, dot_bound hv n]

theorem jump_test (s : ℝ) (v n : V) : test v (jump s v n) = m s v n := by
  simp [test, jump, rankOne, m]
  ring

theorem jump_eq {s : ℝ} {v e : V} (hs : 0 < s) (hs2 : s < 1/2)
    (he : v 0 * e 0 + v 1 * e 1 = 1) (n : V) (hn : (∑ i, n i ^ 2) = 1)
    (a : Fin 1 → ℝ) :
    A s (jump s v n) (rankOne n a) = B v (fun _ => e) (rankOne n a) := by
  have hd : 0 < 1 + s * q n := by linarith only [denom_lower hs hs2 n hn]
  have h := div_mul_cancel₀ (v 0*n 0 + v 1*n 1) hd.ne'
  rw [Fin.sum_univ_two] at hn
  let c := (v 0*n 0 + v 1*n 1) / (1 + s*q n)
  change c * (1 + s*q n) = v 0*n 0 + v 1*n 1 at h
  rw [B_eq, show test v (fun _ => e) = 1 from he]
  change A s (rankOne n (fun _ => c)) (rankOne n a) = _
  simp [A, test, rankOne]
  unfold q at h
  linear_combination (a 0) * h + (a 0 * c) * hn

end Trial

open Trial

/-- The expansion required for identifying the first three moments in
the law, with the same error allowance as the periodic cell estimate. -/
theorem tree_expansion {T : Tree 2} (hT : T.Valid) {s t : ℝ} {v e : V}
    (hs : 0 < s) (hs2 : s < 1/2) (ht : 0 < t) (_ht2 : t < 1/8)
    (hv : v 0 ^2 + v 1^2 ≤ 2) (he : v 0 * e 0 + v 1 * e 1 = 1) :
    |treePower T (probe s t v) (fun _ => e) - shear s e - t * T.frac +
      t^2 * T.mu (m s v) - t^3 * T.K (m s v) (m s v)| ≤ 128*t^4 := by
  have h := power_expansion hT (fun _ => e : X 2 1) (jump s v)
    (fun _ _ => ⟨_,rfl⟩) (jump_eq hs hs2 he) (A_symm s) (B_symm v)
    (Trial.split s t v) (young hs hs2 ht hv)
  have hc (i : T.Leaf) : test v (T.corrector (jump s v) i) = T.tr (m s v) i := by
    rw [corrector_linear]
    simp only [jump_test]
  have hμ : T.mu (m s v) ≤ 1 := by
    apply le_trans (mu_mono hT (r := fun _ => 4) (m_le hs hs2 hv))
    rw [mu_const]
    nlinarith only [sq_nonneg (2*T.frac - 1)]
  have hK : T.avg (fun i => T.chi i * (T.tr (m s v) i * T.tr (m s v) i)) =
      T.K (m s v) (m s v) := by simp only [K, mul_assoc]
  simp only [A_eq, B_eq, show test v (fun _ => e) = 1 from he, one_mul, mul_one, hc, hK] at h
  change shear s e + t*T.frac - t^2*T.mu (m s v) + t^3*T.K (m s v) (m s v)
    - 16*t^4*T.mu (m s v) ≤ _ ∧ _ ≤
      shear s e + t*T.frac - t^2*T.mu (m s v) + t^3*T.K (m s v) (m s v) at h
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, mul_le_mul_of_nonneg_left hμ
    (pow_nonneg ht.le 4), sq_nonneg (t^2)]

end Milton.P5
