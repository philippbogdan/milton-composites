import Milton.P6.Waves
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
Pulling one-dimensional patterns back to the three-torus.  The normal
need only have integer components and be nonzero.  In particular, no
primitivity or alignment with a coordinate axis is required.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Filter UnitAddTorus Set
open scoped Topology Classical InnerProductSpace ENNReal

abbrev Hcircle := Lp ℂ 2 (volume : Measure UnitAddCircle)

/-- Frequency vector of the m-th harmonic pulled back by the fast coordinate. -/
def freq (d : Fin 3 → ℤ) (m : ℤ) (n : ℕ) : Fin 3 → ℤ := (m * (n + 1 : ℤ)) • d

/-- The coordinate transverse to the layers, with n+1 periods. -/
def fast (d : Fin 3 → ℤ) (n : ℕ) : T →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x : T => (n + 1 : ℤ) • ∑ i, d i • x i) (by
    intro x y
    simp [smul_add, Finset.sum_add_distrib])

theorem fast_apply (d : Fin 3 → ℤ) (n : ℕ) (x : T) :
    fast d n x = (n + 1 : ℤ) • ∑ i, d i • x i := rfl

theorem fast_continuous (d : Fin 3 → ℤ) (n : ℕ) : Continuous (fast d n) := by
  change Continuous fun x : T => (n + 1 : ℤ) • ∑ i, d i • x i
  fun_prop

theorem fast_onto {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ) :
    Function.Surjective (fast d n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  change d i ≠ 0 at hi
  intro t
  obtain ⟨u, hu⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ
    (show (n + 1 : ℤ) ≠ 0 by omega) t
  obtain ⟨v, hv⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ hi u
  change d i • v = u at hv
  change (n + 1 : ℤ) • u = t at hu
  refine ⟨Pi.single i v, ?_⟩
  rw [fast_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, hv, hu]
  · intro j _ h
    simp [h]
  · simp

theorem fast_preserving {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ) :
    MeasurePreserving (fast d n) (volume : Measure T) (volume : Measure UnitAddCircle) := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
    change (AddCircle.haarAddCircle (T := (1:ℝ))).IsAddHaarMeasure
    infer_instance
  let : (volume : Measure T).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle))).IsAddHaarMeasure
    infer_instance
  let := Measure.isAddHaarMeasure_map_of_isFiniteMeasure (volume : Measure T)
    (fast d n) (fast_continuous _ _) (fast_onto hd _)
  refine ⟨(fast_continuous d n).measurable, ?_⟩
  change Measure.map (fast d n) volume = Measure.addHaarMeasure ⊤
  symm
  rw [Measure.addHaarMeasure_eq_iff, TopologicalSpace.PositiveCompacts.coe_top,
    Measure.map_apply (fast_continuous d n).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem fast_fourier (d : Fin 3 → ℤ) (m : ℤ) (n : ℕ) (x : T) :
    fourier m (fast d n x) = mFourier (freq d m n) x := by
  change fourier m (fast d n x) = ∏ i, fourier (freq d m n i) (x i)
  simp only [freq, fast_apply, Fin.sum_univ_three, Fin.prod_univ_three, fourier_apply,
    Pi.smul_apply, zsmul_eq_mul, Int.cast_id, smul_add, mul_smul,
    AddCircle.toCircle_add, Circle.coe_mul]

/-- Pullback by the layer coordinate preserves the L² norm. -/
def pull {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ) : Hcircle →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fast d n) (fast_preserving hd n)

theorem pull_ae {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ) (g : Hcircle) :
    ∀ᵐ x : T, pull hd n g x = g (fast d n x) :=
  Lp.coeFn_compMeasurePreserving g (fast_preserving hd n)

theorem pull_mode {d : Fin 3 → ℤ} (hd : d ≠ 0) (n : ℕ) (m : ℤ) :
    pull hd n (fourierLp 2 m) = mode (freq d m n) := by
  apply Lp.ext
  have hf : ∀ᵐ y : UnitAddCircle, (fourierLp 2 m) y = fourier m y := coeFn_fourierLp 2 m
  filter_upwards [pull_ae hd n (fourierLp 2 m), (fast_preserving hd n).quasiMeasurePreserving.ae hf,
    coeFn_mFourierLp 2 (freq d m n)] with x hx hm hk
  exact hx.trans (hm.trans ((fast_fourier _ _ _ _).trans hk.symm))

end Milton.P6
