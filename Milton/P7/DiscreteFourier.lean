import Milton.P7.Bridge
import Milton.P7.Fields
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourier equations of weak second differences

Testing on a character produces a scalar multiplier for each direction.
Cross-multiply two such equalities before passing to the limit. This avoids
requiring convergence of the original potentials in the Hessian criterion.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace ComplexConjugate Topology

private def arg (k : Freq) (v : Plane) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℂ) * (v 0 : ℂ) + (k 1 : ℂ) * (v 1 : ℂ))

private def symb (z : ℂ) (h : ℝ) : ℂ :=
  (Complex.exp (z*h) + Complex.exp (-(z*h)) - 2) / (h : ℂ)^2

private theorem char_add (k : Freq) (x y : T) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  change (∏ i, fourier (k i) (x i + y i)) =
    (∏ i, fourier (k i) (x i)) * (∏ i, fourier (k i) (y i))
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change ((AddCircle.toCircle (k i • (x i + y i))) : ℂ) =
    (AddCircle.toCircle (k i • x i) : ℂ) * (AddCircle.toCircle (k i • y i) : ℂ)
  rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem char_shift (k : Freq) (v : Plane) (h : ℝ) :
    mFourier k (projected (h • v)) = Complex.exp (arg k v * h) := by
  change (∏ i, fourier (k i) (((h • v) i : ℝ) : UnitAddCircle)) = _
  simp only [Fin.prod_univ_two, fourier_coe_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  unfold arg
  ring

private theorem exp_slope (z : ℂ) :
    Tendsto (fun h : ℝ => (Complex.exp (z*h) - 1) / (h : ℂ))
      (𝓝[≠] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ))) z 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul z).cexp
  simpa [Complex.real_smul, div_eq_inv_mul] using hd.tendsto_slope_zero

private theorem symb_limit (z : ℂ) : Tendsto (symb z) (𝓝[≠] 0) (𝓝 (z^2)) := by
  have ht := (exp_slope z).mul (exp_slope (-z)) |>.neg
  rw [mul_neg, neg_neg, ← sq] at ht
  apply ht.congr'
  filter_upwards with h
  dsimp [symb]
  rw [neg_mul, div_mul_div_comm, ← neg_div, sq]
  congr 1
  have he : Complex.exp (z*h) * Complex.exp (-(z*h)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination -he

private def test (k : Freq) (f : T → ℝ) := ∫ x : T, (f x : ℂ) * mFourier (-k) x

private theorem test_shift (k : Freq) (f : T → ℝ) (y : T) :
    (∫ x : T, (f (x+y) : ℂ) * mFourier (-k) x) =
      mFourier (-k) (-y) * test k f := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
    change (AddCircle.haarAddCircle (T := (1 : ℝ))).IsAddHaarMeasure
    infer_instance
  let : (volume : Measure T).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle))).IsAddHaarMeasure
    infer_instance
  unfold test
  rw [← integral_const_mul, ← integral_add_right_eq_self
    (fun x => mFourier (-k) (-y) * ((f x : ℂ) * mFourier (-k) x)) y]
  apply integral_congr_ae
  filter_upwards with x
  have he : mFourier (-k) (-y) * mFourier (-k) (x+y) = mFourier (-k) x := by
    rw [← char_add, show -y + (x + y) = x by abel]
  linear_combination -(f (x+y) : ℂ) * he

private theorem test_delta (k : Freq) (v : Plane) (h : ℝ) {f : T → ℝ} (hf : Continuous f) :
    test k (delta v h f) = symb (arg k v) h * test k f := by
  let y := projected (h • v)
  have hi : ∀ y : T, Integrable (fun x : T => (f (x+y) : ℂ) * mFourier (-k) x) := by
    intro t
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp (hf.comp (continuous_id.add continuous_const))).mul
      (mFourier (-k)).continuous
  have hi₀ : Integrable (fun x : T => (f x : ℂ) * mFourier (-k) x) := by
    simpa using hi 0
  have hneg : -y = projected ((-h) • v) := by
    funext i
    simp [y, projected, PiLp.smul_apply]
  calc
    test k (delta v h f) =
        ∫ x : T, (((f (x+y) : ℂ) * mFourier (-k) x + (f (x + -y) : ℂ) * mFourier (-k) x
          - 2 * ((f x : ℂ) * mFourier (-k) x)) * ((h : ℂ)^2)⁻¹) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [delta, y, sub_eq_add_neg, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        div_eq_mul_inv]
      ring
    _ = (mFourier (-k) (-y) * test k f + mFourier (-k) y * test k f - 2 * test k f) *
        ((h : ℂ)^2)⁻¹ := by
      have hi₂ : Integrable (fun x : T => (f (x+y) : ℂ) * mFourier (-k) x +
          (f (x + -y) : ℂ) * mFourier (-k) x) := (hi y).add (hi (-y))
      rw [integral_mul_const, integral_sub hi₂ (hi₀.const_mul (2 : ℂ)),
        integral_add (hi y) (hi (-y)), integral_const_mul, test_shift, test_shift, neg_neg]
      rfl
    _ = symb (arg k v) h * test k f := by
      have harg : arg (-k) v = -arg k v := by
        simp only [arg, Pi.neg_apply, Int.cast_neg]
        ring
      rw [hneg]
      dsimp [y]
      rw [char_shift, char_shift, harg, Complex.ofReal_neg, neg_mul_neg, neg_mul, symb,
        div_eq_mul_inv]
      ring

private theorem WeakDiff.test_limit {v : Plane} {F : Filter ℕ} {h : ℕ → ℝ} {f : ℕ → T → ℝ}
    {u : H} (hu : WeakDiff v F h f u) (hf : ∀ n, Continuous (f n)) (k : Freq) :
    Tendsto (fun n => symb (arg k v) (h n) * test k (f n)) F (𝓝 (coeff k u)) := by
  apply (hu (mFourierLp 2 k)).congr'
  filter_upwards with n
  rw [← test_delta k v (h n) (hf n)]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 k] with x hx
  rw [hx, mFourier_neg]
  rfl

private theorem WeakDiff.zero {v : Plane} {F : Filter ℕ} [F.NeBot] {h : ℕ → ℝ} {f : ℕ → T → ℝ}
    {u : H} (hu : WeakDiff v F h f u) (hf : ∀ n, Continuous (f n)) :
    coeff 0 u = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (hu.test_limit hf 0) tendsto_const_nhds
  filter_upwards with n
  simp [symb, arg]
  norm_num

private theorem WeakDiff.cross {v w : Plane} {F : Filter ℕ} [F.NeBot] {h : ℕ → ℝ}
    {f : ℕ → T → ℝ} {u t : H} (hu : WeakDiff v F h f u) (ht : WeakDiff w F h f t)
    (hf : ∀ n, Continuous (f n)) (hh : ∀ n, 0 < h n) (h0 : Tendsto h F (𝓝 0))
    (k : Freq) :
    (arg k v)^2 * coeff k t = (arg k w)^2 * coeff k u := by
  have hh' : Tendsto h F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun n => (hh n).ne'⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (((symb_limit (arg k v)).comp hh').mul (ht.test_limit hf k))
    (((symb_limit (arg k w)).comp hh').mul (hu.test_limit hf k))
  filter_upwards with n
  simp only [Function.comp_apply]
  ring


private theorem cross_algebra {a b c d e : ℂ}
    (h₁ : a^2 * d = b^2 * c) (h₂ : a^2 * (c + d + 2 * e) = (a+b)^2 * c) :
    a * e = b * c := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    apply mul_left_cancel₀ hb
    linear_combination h₁
  apply mul_left_cancel₀ ha
  linear_combination (h₂ - h₁) / 2

theorem IsHess.curl {D : Fin 2 → W} (hD : IsHess D) (i : Fin 2) :
    CurlFree (LinearEquiv.refl ℝ _) (D i) := by
  obtain ⟨hs, F, h, f, hF, hp, h0, hf, hd, ht⟩ := hD
  intro k
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hC : C ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have ha : arg k (dir 0) = C * (k 0 : ℂ) := by
    simp [arg, C, dir, EuclideanSpace.single]
  have hb : arg k (dir 1) = C * (k 1 : ℂ) := by
    simp [arg, C, dir, EuclideanSpace.single]
  have hc : arg k (dir 0 + dir 1) = C * ((k 0 : ℂ) + (k 1 : ℂ)) := by
    simp [arg, C, dir, EuclideanSpace.single]
  have h₁ := (hd 0).cross (hd 1) hf hp h0 k
  have h₂ := (hd 0).cross ht hf hp h0 k
  have h₃ := (hd 1).cross ht hf hp h0 k
  simp only [ha, hb, hc, mul_pow, mul_assoc, coeff_add, coeff_smul,
    mul_right_inj' (pow_ne_zero 2 hC)] at h₁ h₂ h₃
  simp only [wave, LinearEquiv.refl_apply, Complex.ofReal_intCast]
  fin_cases i
  · simpa using cross_algebra h₁ h₂
  · rw [add_comm (coeff k (D 0 0)), add_comm (k 0 : ℂ)] at h₃
    simpa [hs] using (cross_algebra h₁.symm h₃).symm

theorem IsHess.zero {D : Fin 2 → W} (hD : IsHess D) (i j : Fin 2) :
    coeff 0 (D i j) = 0 := by
  obtain ⟨hs, F, h, f, hF, hp, h0, hf, hd, ht⟩ := hD
  have h₁ := (hd 0).zero hf
  have h₂ := (hd 1).zero hf
  have h₃ := ht.zero hf
  rw [coeff_add, coeff_add, coeff_smul, h₁, h₂] at h₃
  have h₄ : coeff 0 (D 0 1) = 0 := by linear_combination h₃ / 2
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₄, ← hs]

theorem IsHess.mean_zero {D : Fin 2 → W} (hD : IsHess D) (i : Fin 2) :
    mean (D i) = 0 := by
  funext j
  exact (coeff_zero _).symm.trans (hD.zero i j)

end Milton.P7
