import Milton.Common.RealModes
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
A bounded even real Fourier multiplier on the square torus. The real
sine and cosine coefficients at each pair of opposite lattice points
are multiplied by the same weight.
-/

noncomputable section
namespace Milton.P5

open MeasureTheory UnitAddTorus Milton.Transport Filter
open scoped Milton.Transport InnerProductSpace ComplexConjugate Classical Topology

abbrev Freq := Fin 2 → ℤ

def Weight (w : Freq → ℝ) : Prop :=
  (∀ k, w (-k) = w k) ∧ ∃ C : ℝ, ∀ k, |w k| ≤ C

theorem mode_ext {f g : H 2} (h : ∀ k b, ⟪f, mode k b⟫_ℝ = ⟪g, mode k b⟫_ℝ) :
    f = g := by
  have hc : complexify f = complexify g := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      basis_complexify_inner, basis_complexify_inner, h, h]
  refine Lp.ext ?_
  filter_upwards [coeFn_complexify f, coeFn_complexify g] with x hf hg
  apply Complex.ofReal_injective
  rw [← hf, ← hg, hc]

theorem basis_coeff (f : H 2) (k : Freq) :
    ⟪mFourierBasis k, complexify f⟫_ℂ = mFourierCoeff (fun x => (f x : ℂ)) k := by
  rw [basis_complexify_inner, coeff_real]

private theorem conj_coeff (f : H 2) (k : Freq) :
    ⟪complexify f, mFourierBasis (-k)⟫_ℂ = ⟪mFourierBasis k, complexify f⟫_ℂ := by
  rw [basis_neg_split, inner_sub_right, inner_smul_right, complexify_inner, complexify_inner,
    basis_complexify_inner, mul_comm Complex.I]

private theorem real_coeff (g : CH 2) (k : Freq) :
    ⟪mFourierBasis k, complexify (Complex.reCLM.compLp g)⟫_ℂ +
      ⟪mFourierBasis k, complexify (Complex.reCLM.compLp g)⟫_ℂ =
    ⟪mFourierBasis k, g⟫_ℂ + ⟪g, mFourierBasis (-k)⟫_ℂ := by
  simp only [L2.inner_def]
  have h := L2.integrable_inner (𝕜 := ℂ) (mFourierBasis k) (complexify (Complex.reCLM.compLp g))
  rw [← integral_add h h,
    ← integral_add (L2.integrable_inner (𝕜 := ℂ) (mFourierBasis k) g)
      (L2.integrable_inner (𝕜 := ℂ) g (mFourierBasis (-k)))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexify (Complex.reCLM.compLp g), Complex.reCLM.coeFn_compLp g,
    coeFn_basis k, coeFn_basis (-k)] with x hf hg hp hn
  simp only [hf, hg, hp, hn, mFourier_neg, RCLike.inner_apply]
  apply Complex.ext <;> simp <;> ring

private def diag (w : Freq → ℝ) (f : H 2) (h : Weight w) :
    lp (fun _ : Freq => ℂ) 2 :=
  ⟨fun k => (w k : ℂ) * mFourierBasis.repr (complexify f) k, by
    obtain ⟨C,hC⟩ := h.2
    apply ((lp.memℓp (mFourierBasis.repr (complexify f))).const_smul (C : ℂ)).mono'
    intro k
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC k).trans (le_abs_self C)) (norm_nonneg _)⟩

/-- Total definition. The multiplier lemmas require a bounded even weight. -/
def mult (w : Freq → ℝ) (f : H 2) : H 2 :=
  if h : Weight w then Complex.reCLM.compLp (mFourierBasis.repr.symm (diag w f h)) else 0

variable {w v : Freq → ℝ}

theorem mult_basis (h : Weight w) (f : H 2) (k : Freq) :
    ⟪mFourierBasis k, complexify (mult w f)⟫_ℂ =
      (w k : ℂ) * ⟪mFourierBasis k, complexify f⟫_ℂ := by
  let g := mFourierBasis.repr.symm (diag w f h)
  have hg (i : Freq) :
      ⟪mFourierBasis i, g⟫_ℂ = (w i : ℂ)*⟪mFourierBasis i, complexify f⟫_ℂ := by
    rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply]
    unfold g
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hr := real_coeff g k
  rw [hg, ← inner_conj_symm g (mFourierBasis (-k)), hg, map_mul, Complex.conj_ofReal,
    h.1, inner_conj_symm, conj_coeff] at hr
  rw [mult, dite_eq_left h]
  rw [← two_mul, ← two_mul] at hr
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hr

theorem mult_mode (h : Weight w) (f : H 2) (k : Freq) (b : Bool) :
    ⟪mult w f, mode k b⟫_ℝ = w k * ⟪f, mode k b⟫_ℝ := by
  have he := mult_basis h f k
  rw [basis_complexify_inner, basis_complexify_inner] at he
  cases b
  · simpa using congrArg Complex.re he
  · simpa using congrArg Complex.im he

theorem mult_coeff (h : Weight w) (f : H 2) (k : Freq) :
    mFourierCoeff (fun x => (mult w f x : ℂ)) k =
      (w k : ℂ) * mFourierCoeff (fun x => (f x : ℂ)) k := by
  rw [← basis_coeff, ← basis_coeff, mult_basis h]

theorem parseval (f : H 2) :
    HasSum (fun k => ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) (‖f‖ ^ 2) := by
  have hs := mFourierBasis.hasSum_inner_mul_inner (complexify f) (complexify f)
  rw [complexify_inner, real_inner_self_eq_norm_sq] at hs
  apply Complex.hasSum_ofReal.mp
  refine hs.congr_fun ?_
  intro k
  rw [← inner_conj_symm (complexify f), basis_coeff, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem mult_norm_hasSum (h : Weight w) (f : H 2) :
    HasSum (fun k => w k ^ 2 * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2)
      (‖mult w f‖ ^ 2) := by
  refine (parseval (mult w f)).congr_fun ?_
  intro k
  rw [mult_coeff h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem mult_norm_sq (h : Weight w) (f : H 2) :
    ‖mult w f‖ ^ 2 = ∑' k, w k ^ 2 * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2 :=
  (mult_norm_hasSum h f).tsum_eq.symm

theorem inner_mult_hasSum (h : Weight w) (f : H 2) :
    HasSum (fun k => w k * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2)
      ⟪f, mult w f⟫_ℝ := by
  have hs := mFourierBasis.hasSum_inner_mul_inner (complexify f) (complexify (mult w f))
  rw [complexify_inner] at hs
  apply Complex.hasSum_ofReal.mp
  refine hs.congr_fun ?_
  intro k
  rw [← inner_conj_symm (complexify f), mult_basis h, basis_coeff,
    mul_comm _ ((w k : ℂ) * _), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

theorem Weight.add (h : Weight w) (h' : Weight v) : Weight (fun k => w k + v k) := by
  obtain ⟨C,hC⟩ := h.2
  obtain ⟨D,hD⟩ := h'.2
  exact ⟨fun k => by simp only [h.1, h'.1], C+D,
    fun k => (abs_add_le _ _).trans (add_le_add (hC k) (hD k))⟩

theorem Weight.sub (h : Weight w) (h' : Weight v) : Weight (fun k => w k - v k) := by
  obtain ⟨C,hC⟩ := h.2
  obtain ⟨D,hD⟩ := h'.2
  exact ⟨fun k => by simp only [h.1, h'.1], C+D,
    fun k => (abs_sub _ _).trans (add_le_add (hC k) (hD k))⟩

theorem Weight.smul (h : Weight w) (a : ℝ) : Weight (fun k => a * w k) := by
  obtain ⟨C,hC⟩ := h.2
  refine ⟨fun k => by simp only [h.1], |a| * C, ?_⟩
  intro k
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg a)

theorem mult_add (h : Weight w) (h' : Weight v) (f : H 2) :
    mult (fun k => w k + v k) f = mult w f + mult v f := by
  apply mode_ext
  intro k b
  rw [inner_add_left, mult_mode h, mult_mode h', mult_mode (h.add h'), add_mul]

theorem mult_sub (h : Weight w) (h' : Weight v) (f : H 2) :
    mult (fun k => w k - v k) f = mult w f - mult v f := by
  apply mode_ext
  intro k b
  rw [inner_sub_left, mult_mode h, mult_mode h', mult_mode (h.sub h'), sub_mul]

theorem mult_smul (h : Weight w) (a : ℝ) (f : H 2) :
    mult (fun k => a * w k) f = a • mult w f := by
  apply mode_ext
  intro k b
  rw [real_inner_smul_left, mult_mode h, mult_mode (h.smul a), mul_assoc]

theorem mult_tendsto {ι : Type} {l : Filter ι} {a : ι → Freq → ℝ} {C : ℝ}
    (ha : ∀ i, Weight (a i)) (hw : Weight w) (hC : ∀ i k, |a i k| ≤ C)
    (hl : ∀ k, Tendsto (fun i => a i k) l (𝓝 (w k))) (f : H 2) :
    Tendsto (fun i => mult (a i) f) l (𝓝 (mult w f)) := by
  obtain ⟨D,hD⟩ := hw.2
  let c (k : Freq) := ‖mFourierCoeff (fun x => (f x : ℂ)) k‖^2
  have hsum : Summable (fun k => (C+D)^2 * c k) :=
    (parseval f).summable.mul_left _
  have hsq : Tendsto (fun i => ∑' k, (a i k - w k)^2 * c k) l (𝓝 (∑' _k : Freq, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro k
      simpa using (((hl k).sub_const (w k)).pow 2).mul_const (c k)
    · refine Eventually.of_forall (fun i k => ?_)
      have hc : 0 ≤ c k := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hc)]
      apply mul_le_mul_of_nonneg_right _ hc
      rw [sq_le_sq]
      exact ((abs_sub _ _).trans (add_le_add (hC i k) (hD k))).trans (le_abs_self _)
  rw [tsum_zero] at hsq
  have he (i) : ∑' k, (a i k - w k)^2 * c k = ‖mult (a i) f - mult w f‖ ^ 2 := by
    rw [← mult_sub (ha i) hw, mult_norm_sq ((ha i).sub hw)]
  simp_rw [he] at hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto _).comp hsq

end Milton.P5
