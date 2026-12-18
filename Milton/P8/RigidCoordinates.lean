import Milton.P8.RigidReadings
import Milton.Common.Isotropic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Physical and lattice coordinates for the axial equations. In particular
the spin is a skew map in physical coordinates, even when the chosen
basis is oblique. Transforming a skew form by congruence preserves the
skew condition and all its lattice readings.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ} {e H : V d} {A : X d →L[ℝ] X d}

def ev (i : Fin d) : X d := Pi.single i 1

@[simp] theorem ev_dot (i : Fin d) (x : X d) : dotProduct (ev i) x = x i := by
  simp [ev, dotProduct, Pi.single_apply, ite_mul]

@[simp] theorem dot_ev (x : X d) (i : Fin d) : dotProduct x (ev i) = x i := by
  rw [dotProduct_comm,ev_dot]

theorem expansion (x : X d) : ∑ i, x i • ev i = x := by
  ext j
  simp [ev, Finset.sum_apply, Pi.single_apply]

theorem ev_sum : (∑ i : Fin d, ev i) = step none := by
  simpa [step] using expansion (fun _ : Fin d => (1 : ℝ))

def stretchMap (H : V d) : X d →ₗ[ℝ] X d where
  toFun := stretch H
  map_add' := by
    intro x y
    ext i
    simp [stretch, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    ext i
    simp only [stretch,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem stretch_ev (H : V d) (i j : Fin d) :
    stretch H (ev j) i = H.val (i,j) :=
  dot_ev (fun k => H.val (i,k)) j

theorem stretch_symm (H : V d) (x y : X d) :
    dotProduct x (stretch H y) = dotProduct y (stretch H x) := by
  simp only [stretch,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [H.property j i]
  ring

theorem spin_skew (hA : Spin A) (x y : X d) :
    dotProduct x (A y) = -dotProduct y (A x) := by
  have h := hA (x+y)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,hA x,hA y] at h
  linarith

def row (L : Lattice d) (i : Fin d) : X d := fun j => L.symm (ev j) i

theorem row_apply (L : Lattice d) (i : Fin d) (x : X d) :
    dotProduct (row L i) x = L.symm x i := by
  have he := congrArg (fun u => L.symm u i) (expansion x)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at he
  rw [dotProduct_comm]
  exact he

theorem row_expansion (L : Lattice d) (j : Fin d) :
    (∑ i, (row L i j) • L (ev i)) = ev j := by
  have h := congrArg L (expansion (L.symm (ev j)))
  simp only [map_sum, map_smul, L.apply_symm_apply] at h
  exact h

def column (L : Lattice d) (e : V d) (i : Fin d) : X d :=
  L.symm (stretch e (row L i))

theorem column_apply (L : Lattice d) (e : V d) (i j : Fin d) :
    column L e i j = dotProduct (row L j) (stretch e (row L i)) :=
  (row_apply L j _).symm

theorem column_symm (L : Lattice d) (e : V d) (i j : Fin d) :
    column L e i j = column L e j i := by
  rw [column_apply, column_apply, stretch_symm]

theorem column_add (L : Lattice d) (e f : V d) (i : Fin d) :
    column L (e+f) i = column L e i + column L f i := by
  have he (x : X d) : stretch (e+f) x = stretch e x + stretch f x := by
    ext k
    change (∑ j, (e.val (k,j) + f.val (k,j)) * x j) = _ + _
    simp only [stretch,add_mul,Finset.sum_add_distrib]
  rw [column,he,map_add]
  rfl

theorem trace_in_lattice (L : Lattice d) (T : X d →ₗ[ℝ] X d) :
    (∑ i, dotProduct (row L i) (T (L (ev i)))) = ∑ j, T (ev j) j := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun x => T x j) (row_expansion L j)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h
  exact h

theorem column_trace (L : Lattice d) (e : V d) (T : X d →ₗ[ℝ] X d) :
    (∑ i, dotProduct (L (column L e i)) (T (L (ev i)))) =
      ∑ i, ∑ j, e.val (i,j) * T (ev i) j := by
  calc
    _ = ∑ i, dotProduct (row L i) (stretch e (T (L (ev i)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [column, L.apply_symm_apply, dotProduct_comm, stretch_symm]
    _ = _ := trace_in_lattice L ((stretchMap e).comp T)

theorem column_work (L : Lattice d) (e H : V d) :
    (∑ i, dotProduct (L (column L e i)) (stretch H (L (ev i)))) = ⟪e,H⟫_ℝ := by
  refine (column_trace L e (stretchMap H)).trans ?_
  rw [inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change e.val (i,j) * stretch H (ev i) j = _
  rw [stretch_ev, H.property]

theorem column_spin (L : Lattice d) (e : V d) (hA : Spin A) :
    (∑ i, dotProduct (L (column L e i)) (A (L (ev i)))) = 0 := by
  refine (column_trace L e A.toLinearMap).trans ?_
  have hs (i j : Fin d) : A (ev i) j = -A (ev j) i := by
    simpa only [ev_dot] using spin_skew hA (ev j) (ev i)
  have h : (∑ i, ∑ j, e.val (i,j) * A (ev i) j) =
      -(∑ i, ∑ j, e.val (i,j) * A (ev i) j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [e.property j i, hs j i, mul_neg]
  change (∑ i, ∑ j, e.val (i,j) * A (ev i) j) = 0
  linarith only [h]

def spinTransfer (L : Lattice d) (W : X d →ₗ[ℝ] X d) : X d →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j => dotProduct (L.symm (ev j)) (W (L.symm x))
    map_add' := by
      intro x y
      ext i
      simp only [map_add, dotProduct_add, Pi.add_apply]
    map_smul' := by
      intro a x
      ext i
      simp only [map_smul, dotProduct_smul, Pi.smul_apply, RingHom.id_apply] }

theorem spinTransfer_dot (L : Lattice d) (W : X d →ₗ[ℝ] X d) (x y : X d) :
    dotProduct (L x) (spinTransfer L W (L y)) = dotProduct x (W y) := by
  have he : (∑ i, (L x) i • L.symm (ev i)) = x := by
    have h := congrArg L.symm (expansion (L x))
    simp only [map_sum,map_smul,L.symm_apply_apply] at h
    exact h
  change (∑ i, L x i * dotProduct (L.symm (ev i)) (W (L.symm (L y)))) = _
  rw [L.symm_apply_apply]
  have h := congrArg (fun z => dotProduct z (W y)) he
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at h
  exact h

theorem spinTransfer_spin (L : Lattice d) (W : X d →ₗ[ℝ] X d)
    (hW : ∀ x, dotProduct x (W x) = 0) : Spin (spinTransfer L W) := by
  intro x
  obtain ⟨u,rfl⟩ := L.surjective x
  rw [spinTransfer_dot,hW]

end Milton.P8.Rigid.Algebra
