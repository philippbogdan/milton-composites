import Milton.P8.RigidCoordinates

/-!
One hyperplane is the sum of readings along the coordinate periods and
their diagonal. Shifting each coordinate-bar direction by the same
vector is compensated by the diagonal. All equations use the same
physical spin for that hub.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {e H : V d} {A : X d →L[ℝ] X d}
variable {L : Lattice d}

def bars (L : Lattice d) (e : V d) (v : X d) : Dir d → X d
  | some i => column L e i - v
  | none => v

def reading (L : Lattice d) (H : V d) (A : X d →L[ℝ] X d) (x y : X d) : ℝ :=
  dotProduct (L x) (stretch H (L y) - A (L y))

def imposed (L : Lattice d) (H : V d) (x y : X d) : ℝ :=
  dotProduct (L x) (stretch H (L y))

theorem reading_transfer (L : Lattice d) (H : V d) (W : X d →ₗ[ℝ] X d)
    (x y : X d) :
    reading L H (spinTransfer L W) x y = imposed L H x y - dotProduct x (W y) := by
  rw [reading, dotProduct_sub, spinTransfer_dot, imposed]

theorem sum_readings (L : Lattice d) (e H : V d) (v : X d) (hA : Spin A) :
    (∑ i, reading L H A (bars L e v (some i)) (ev i)) +
      reading L H A v (step none) = ⟪e,H⟫_ℝ := by
  have he (i) : reading L H A (bars L e v (some i)) (ev i) =
      dotProduct (L (column L e i)) (stretch H (L (ev i))) -
      dotProduct (L (column L e i)) (A (L (ev i))) - reading L H A v (ev i) := by
    rw [reading, bars, map_sub, sub_dotProduct, dotProduct_sub, reading]
  have hv : (∑ i, reading L H A v (ev i)) = reading L H A v (step none) := by
    let T := stretchMap H - A.toLinearMap
    change (∑ i, dotProduct (L v) (T (L (ev i)))) = dotProduct (L v) (T (L (step none)))
    rw [← ev_sum,map_sum,map_sum,dotProduct_sum]
  simp only [he, Finset.sum_sub_distrib, column_work, column_spin L e hA, hv,
    sub_zero,sub_add_cancel]

theorem fits_all (L : Lattice d) (e H : V d) (v : X d)
    (hsolve : ∃ A, Spin A ∧ ∀ i, reading L H A (bars L e v (some i)) (ev i) = 0) :
    Fits L Finset.univ (bars L e v) H ↔ ⟪e,H⟫_ℝ = 0 := by
  constructor
  · rintro ⟨A,hA,h⟩
    have hc (i) : reading L H A (bars L e v (some i)) (ev i) = 0 :=
      h (some i) (Finset.mem_univ _)
    have hd : reading L H A v (step none) = 0 := h none (Finset.mem_univ _)
    rw [← sum_readings L e H v hA]
    simp only [hc, Finset.sum_const_zero, hd, zero_add]
  · intro he
    obtain ⟨A,hA,h⟩ := hsolve
    refine ⟨A,hA,?_⟩
    rintro (_|i) _
    · have hs := sum_readings L e H v hA
      simp only [h, Finset.sum_const_zero, zero_add, he] at hs
      exact hs
    · exact h i

end Milton.P8.Rigid.Algebra
