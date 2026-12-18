import Milton.P9.Normalized

/-!
One finite transition in a branching joint. Child boxes are centered
on the axial midplane. The stress on each child is an exact rescaled
copy of the incoming stress with an equal fraction of its force.
-/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set
open scoped ContDiff ENNReal

variable {d : ℕ}

abbrev Child (i : Fin d) := {j : Fin d // j ≠ i} → Bool

def radius (d : ℕ) : ℝ :=
  if d = 2 then 1/8 else if d ≤ 3 then 1/3 else (2/3 : ℝ) ^ (((d-1 : ℕ) : ℝ)⁻¹) / 2

theorem radius_bounds (d : ℕ) : 0 < radius d ∧ radius d < 1/2 := by
  unfold radius
  split_ifs with h h'
  · norm_num
  · norm_num
  have hp : (0:ℝ) < (d-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num),
    div_lt_div_of_pos_right (Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hp))
      (by norm_num)⟩

def center {i : Fin d} (a : Child i) : X d :=
  fun j => if h : j = i then 0 else if a ⟨j,h⟩ then 1/2 else -1/2

def put {i : Fin d} (a : Child i) (x : X d) : X d := center a + radius d • x

def box {i : Fin d} (a : Child i) : Set (X d) := put a '' barBox d

def gain (d : ℕ) : ℝ := ((2 : ℝ)^(d-1) * radius d ^ (d-1))⁻¹

structure Node (i : Fin d) (p : ℝ → ℝ) (n : ℕ) (C : ℝ)
    (S : Set (X d)) (σ : Field d) : Prop where
  shape : JointSet i S
  clear : ∀ x ∈ S, radius d ≤ |x i|
  area : Measure.hausdorffMeasure ((d:ℝ)-1) (frontier S) ≤ ENNReal.ofReal (C * 2^n)
  correct : LocalCorrection σ
  bound : (∫ x, ‖σ x‖^2) ≤ C
  transmit : ∀ (a : Child i) x, x ∈ barBox d →
    background i p (put a x) + σ (put a x) = gain d • background i p x
  vanishes : ∀ x ∈ barBox d \ S, (∀ a : Child i, x ∉ box a) →
    background i p x + σ x = 0
  bend : ∀ v : X d, v i = 0 → ∃ u : X d → X d,
    ContDiff ℝ ∞ u ∧ (∀ x, x i ≤ -3/4 → u x = 0) ∧
    (∀ x, -1/2 ≤ x i → u x = v) ∧
    (∫ x in S, ‖sym (jac u x)‖^2) ≤ C * ‖v‖^2 / 4^n

def Available (i : Fin d) (p : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ S σ, Node i p n C S σ

end Milton.P9.Branch
