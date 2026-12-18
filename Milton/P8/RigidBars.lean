import Milton.P8.RigidQuadratic
import Milton.P8.RigidPlanes
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
Spatial hub. Three spin variables solve the coordinate-bar equations.
A triangular initial choice of the three offsets has nonzero determinant.
A common scalar perturbation avoids all four zero axial readings.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic Filter Topology
open scoped InnerProductSpace

def spaceSpin (u v w : ℝ) : X 3 →ₗ[ℝ] X 3 where
  toFun x := ![u*x 1+v*x 2,-u*x 0+w*x 2,-v*x 0-w*x 1]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro a x
    ext i
    fin_cases i <;> simp <;> ring

theorem spaceSpin_skew (u v w : ℝ) (x : X 3) :
    dotProduct x (spaceSpin u v w x) = 0 := by
  simp [spaceSpin,dotProduct,Fin.sum_univ_succ]
  ring

theorem spin_solve {a b c d e g : ℝ} (h : a*d*e+b*c*g ≠ 0) (x y z : ℝ) :
    ∃ u v w : ℝ, a*u+b*v=x ∧ c*u+d*w=y ∧ e*v+g*w=z := by
  let D := a*d*e+b*c*g
  refine ⟨(d*e*x+b*g*y-b*d*z)/D, (c*g*x-a*g*y+a*d*z)/D,
    (-c*e*x+a*e*y+b*c*z)/D, ?_, ?_, ?_⟩ <;>
    unfold D <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

def spinDet (b : Dir 3 → X 3) : ℝ :=
    (-b (some 0) 1) * (-b (some 1) 2) * b (some 2) 0 +
    (-b (some 0) 2) * b (some 1) 0 * b (some 2) 1

theorem space_solve (L : Lattice 3) (H : V 3) (b : Dir 3 → X 3)
    (h : spinDet b ≠ 0) :
    ∃ A, Spin A ∧ ∀ i, reading L H A (b (some i)) (ev i) = 0 := by
  let r := fun i => imposed L H (b (some i)) (ev i)
  obtain ⟨u,v,w,h₁,h₂,h₃⟩ := spin_solve
    (a := -b (some 0) 1) (b := -b (some 0) 2)
    (c := b (some 1) 0) (d := -b (some 1) 2)
    (e := b (some 2) 0) (g := b (some 2) 1) h (r 0) (r 1) (r 2)
  refine ⟨_,spinTransfer_spin L (spaceSpin u v w) (spaceSpin_skew u v w),fun i => ?_⟩
  rw [reading_transfer,sub_eq_zero]
  change r i = _
  fin_cases i
  · change r 0 = dotProduct (b (some 0)) (spaceSpin u v w (ev 0))
    rw [← h₁]
    simp [spaceSpin,dotProduct,ev,Fin.sum_univ_succ]
  · change r 1 = dotProduct (b (some 1)) (spaceSpin u v w (ev 1))
    rw [← h₂]
    simp [spaceSpin,dotProduct,ev,Fin.sum_univ_succ]
  · change r 2 = dotProduct (b (some 2)) (spaceSpin u v w (ev 2))
    rw [← h₃]
    simp [spaceSpin,dotProduct,ev,Fin.sum_univ_succ]

def barShift (L : Lattice 3) (e : V 3) (t : ℝ) : X 3 :=
  ![column L e 1 0 + t, column L e 1 0 + 1 + t, column L e 1 2 + 1 + t]

theorem shift_continuous (L : Lattice 3) (e : V 3) :
    Continuous (fun t => spinDet (bars L e (barShift L e t))) := by
  simp [spinDet,bars,barShift]
  fun_prop

theorem shift_initial (L : Lattice 3) (e : V 3) :
    spinDet (bars L e (barShift L e 0)) = column L e 2 0 - column L e 1 0 := by
  simp [spinDet,bars,barShift,column_symm L e 0 1]

theorem shift_exists (L : Lattice 3) (e : V 3) (he : goodThree L e) :
    ∃ v, spinDet (bars L e v) ≠ 0 ∧ ∀ i, bars L e v i (axis i) ≠ 0 := by
  have h0 : spinDet (bars L e (barShift L e 0)) ≠ 0 := by
    rw [shift_initial]
    exact sub_ne_zero.mpr (Ne.symm he)
  obtain ⟨t,hs,h₁,h₂,h₃,h₄⟩ := ((near_nonzero (shift_continuous L e) h0).and
    ((near_avoid (-column L e 1 0)).and
    ((near_avoid (column L e 0 0 - column L e 1 0)).and
    ((near_avoid (column L e 1 1 - column L e 1 0 - 1)).and
    (near_avoid (column L e 2 2 - column L e 1 2 - 1)))))).exists
  refine ⟨_,hs,?_⟩
  rintro (_|i)
  · change column L e 1 0 + t ≠ 0
    intro h
    apply h₁
    linarith
  · fin_cases i
    · change column L e 0 0 - (column L e 1 0 + t) ≠ 0
      intro h
      apply h₂
      linarith
    · change column L e 1 1 - (column L e 1 0 + 1 + t) ≠ 0
      intro h
      apply h₃
      linarith
    · change column L e 2 2 - (column L e 1 2 + 1 + t) ≠ 0
      intro h
      apply h₄
      linarith

theorem space_hub (L : Lattice 3) (e : V 3) (he : goodThree L e) :
    ∃ b : Dir 3 → X 3, (∀ i, b i (axis i) ≠ 0) ∧
      ∀ H, Fits L Finset.univ b H ↔ ⟪e,H⟫_ℝ = 0 := by
  obtain ⟨v,hv,hb⟩ := shift_exists L e he
  exact ⟨_,hb,fun H => fits_all L e H v (space_solve L H _ hv)⟩

end Milton.P8.Rigid.Algebra
