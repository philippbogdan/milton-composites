import Milton.Common.Circle
import Milton.Common.Periodic.Scalar

/-! Character formulas for dilations, one-dimensional phases and
integer linear transformations. -/

noncomputable section
namespace Milton.Bounds

open UnitAddTorus MeasureTheory

variable {d : ℕ}

theorem character_dot (k : Frequency d) (x : T d) :
    mFourier k x = (dotCircle k x).toCircle := by
  change (∏ i, fourier (k i) (x i)) = (∑ i, k i • x i).toCircle
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddCircle.toCircle_add,
      Circle.coe_mul, fourier_apply, ih]

theorem dotCircle_zsmul (k : Frequency d) (n : ℤ) (x : T d) :
    dotCircle (n • k) x = n • dotCircle k x := by
  simp only [dotCircle, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem mode_dilate (k : Frequency d) (n : ℕ) (b : Bool) (x : T d) :
    mode k b (n • x) = mode (n • k) b x := by
  have h : dotCircle k (n • x) = dotCircle (n • k) x := by
    have he (i : Fin d) : k i • (n • x i) = ((n:ℤ) * k i) • x i := by
      rw [mul_smul, natCast_zsmul, smul_comm]
    simp only [dotCircle, Pi.smul_apply, he, nsmul_eq_mul]
  simp only [mode, character_dot, h]

def circlePhase (k : Frequency d) (x : T d) : T 1 := fun _ => dotCircle k x

scoped instance cellHaar (d : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (T d)) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

theorem mp_circlePhase {k : Frequency d} (hk : k ≠ 0) :
    MeasurePreserving (circlePhase k) volume volume := by
  let φ : T d →+ T 1 :=
    { toFun := circlePhase k
      map_zero' := by ext i; simp [circlePhase,dotCircle]
      map_add' := by intro x y; ext i; simp [circlePhase,dotCircle, smul_add,
        Finset.sum_add_distrib] }
  have hφ : Continuous φ := continuous_pi fun _ => continuous_dotCircle k
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    refine ⟨Pi.single i (DivisibleBy.div (y 0) (k i)), ?_⟩
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (∑ l, k l • Pi.single i (DivisibleBy.div (y 0) (k i)) l) = y 0
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, DivisibleBy.div_cancel (y 0) hi]
    · exact fun j _ hji => by rw [Pi.single_eq_of_ne hji,smul_zero]
    · simp
  exact mp_compact_surjective φ hφ hs

theorem mode_circlePhase (k : Frequency d) (m : Frequency 1) (b : Bool) (x : T d) :
    mode m b (circlePhase k x) = mode ((m 0) • k) b x := by
  have he : dotCircle m (circlePhase k x) = dotCircle ((m 0) • k) x := by
    rw [dotCircle_zsmul]
    change (∑ i : Fin 1, m i • dotCircle k x) = _
    rw [Fin.sum_univ_one]
  simp only [mode, character_dot, he]

end Milton.Bounds
