import Milton.P5.Probe
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Continuous real symbols on the circle of unit normals. All electrical
symbols used here are even under reversal of a normal. The multiplier
at zero Fourier frequency will always be zero.
-/

noncomputable section
namespace Milton.P5

open Set
open scoped Classical

abbrev Dir := {n : V // (∑ i, n i ^ 2) = 1}

theorem unit_eq (n : Dir) : n.val 0 ^ 2 + n.val 1 ^ 2 = 1 := by
  simpa only [Fin.sum_univ_two] using n.property

scoped instance compactDir : CompactSpace Dir := by
  apply (isCompact_iff_compactSpace (s := {n : V | (∑ i, n i ^ 2) = 1})).mp
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : Fin 2 => (-1:ℝ)) (b := fun _ => (1:ℝ)))
  · exact isClosed_eq (by simp only [Fin.sum_univ_two]; fun_prop) continuous_const
  intro n hn
  have h := unit_eq ⟨n,hn⟩
  change n 0 ^ 2 + n 1 ^ 2 = 1 at h
  have he (i : Fin 2) : |n i| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    fin_cases i <;> simp only [sq_abs] <;> nlinarith! only [h, sq_nonneg (n 0), sq_nonneg (n 1)]
  exact ⟨fun i => (abs_le.mp (he i)).1, fun i => (abs_le.mp (he i)).2⟩

abbrev Symb := C(Dir, ℝ)

def extend (a : Symb) (n : V) : ℝ :=
  if h : (∑ i, n i ^ 2) = 1 then a ⟨n,h⟩ else 0

theorem extend_unit (a : Symb) (n : V) (hn : (∑ i, n i ^ 2) = 1) :
    extend a n = a ⟨n,hn⟩ := by simp [extend, hn]

theorem extend_add (a b : Symb) :
    extend (a+b) = fun n => extend a n + extend b n := by
  funext n
  by_cases h : (∑ i, n i ^ 2) = 1 <;> simp [extend,h, -Fin.sum_univ_two]

theorem extend_smul (c : ℝ) (a : Symb) :
    extend (c • a) = fun n => c * extend a n := by
  funext n
  by_cases h : (∑ i, n i ^ 2) = 1 <;> simp [extend,h, -Fin.sum_univ_two]

theorem extend_mul (a b : Symb) :
    extend (a*b) = fun n => extend a n * extend b n := by
  funext n
  by_cases h : (∑ i, n i ^ 2) = 1 <;> simp [extend,h, -Fin.sum_univ_two]

def coord (i : Fin 2) : Symb := ⟨fun n => n.val i, (continuous_apply i).comp continuous_subtype_val⟩

def Q : Symb := ⟨fun n => q n.val, by exact (continuous_const.mul (coord 0).continuous).mul (coord 1).continuous⟩

def lin (v : V) : Symb := v 0 • coord 0 + v 1 • coord 1

def Hsym (v : V) : Symb := lin v * lin v

theorem Hsym_apply (v : V) (n : Dir) :
    Hsym v n = (v 0 * n.val 0 + v 1 * n.val 1)^2 := by
  rw [pow_two]
  rfl

theorem Q_apply (n : Dir) : Q n = 2*n.val 0*n.val 1 := rfl

theorem Q_bound (n : Dir) : |Q n| ≤ 1 := by
  rw [Q_apply, abs_le]
  constructor <;> nlinarith only [unit_eq n, sq_nonneg (n.val 0+n.val 1),
    sq_nonneg (n.val 0-n.val 1)]

theorem Hsym_nonneg (v : V) (n : Dir) : 0 ≤ Hsym v n := by
  rw [Hsym_apply]
  exact sq_nonneg _

theorem Hsym_le {v : V} (hv : v 0^2 + v 1^2 ≤ 2) (n : Dir) : Hsym v n ≤ 2 := by
  rw [Hsym_apply]
  have h := congrArg (fun x => x * (v 0^2 + v 1^2)) (unit_eq n)
  linarith only [h, hv, sq_nonneg (v 0 * n.val 1 - v 1 * n.val 0)]

theorem inverse_unit (a : Symb) (ha : ∀ n : Dir, 0 < a n) : IsUnit a := by
  apply IsUnit.of_mul_eq_one (⟨fun n => (a n)⁻¹,
    a.continuous.inv₀ (fun n => (ha n).ne')⟩ : Symb)
  ext n
  exact mul_inv_cancel₀ (ha n).ne'

theorem inverse_apply (a : Symb) (ha : ∀ n : Dir, 0 < a n) (n : Dir) :
    Ring.inverse a n = (a n)⁻¹ := by
  have hm := congrArg (fun f : Symb => f n) (Ring.inverse_mul_cancel a (inverse_unit a ha))
  exact eq_inv_of_mul_eq_one_left hm

def den (s : ℝ) : Symb := 1 + s • Q

theorem den_pos {s : ℝ} (hs : -1 < s) (hs' : s < 1) (n : Dir) : 0 < den s n := by
  have h : |s * Q n| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Q_bound n))
      (abs_lt.mpr ⟨hs,hs'⟩)
  change 0 < 1 + s*Q n
  linarith only [(abs_lt.mp h).1]

def signal (s : ℝ) (v : V) : Symb := Hsym v * Ring.inverse (den s)

theorem signal_apply {s : ℝ} (hs : -1 < s) (hs' : s < 1) (v : V) (n : Dir) :
    signal s v n = m s v n.val := by
  rw [signal, ContinuousMap.mul_apply, Hsym_apply, inverse_apply _ (den_pos hs hs'), m,
    div_eq_mul_inv]
  rfl

def atten (u : ℝ) : Symb := 1 - u • (Q * Q)

theorem atten_pos {u : ℝ} (hu : u < 1) (n : Dir) : 0 < atten u n := by
  change 0 < 1 - u * (Q n * Q n)
  have hq := Q_bound n
  by_cases h : 0 ≤ u
  · have h1 : Q n * Q n ≤ 1 := by
      nlinarith only [sq_abs (Q n), (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hq]
    linarith only [hu, mul_le_of_le_one_right h h1]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (mul_self_nonneg (Q n))]

def alpha (u : ℝ) : Symb := Ring.inverse (atten u)

theorem alpha_apply {u : ℝ} (hu : u < 1) (n : Dir) :
    alpha u n = (1 - u * Q n ^ 2)⁻¹ := by
  rw [alpha, inverse_apply _ (atten_pos hu), pow_two]
  rfl

end Milton.P5
