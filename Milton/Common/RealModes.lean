import Milton.Defs.TransportCell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Real Fourier coordinates for the transport cell. The complex exponentials
in the torus Hilbert basis supply both the zero-frequency tests and the
closed-span criterion, without any assumption on summability of the
ordinary Fourier series.
-/
noncomputable section
namespace Milton.Transport

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ}

theorem coeFn_mode (k : Fin d → ℤ) (b : Bool) :
    ∀ᵐ x : T d, mode k b x = if b then (mFourier k x).im else (mFourier k x).re := by
  cases b <;> exact ContinuousMap.coeFn_toLp volume _

abbrev CH (d : ℕ) := Lp ℂ 2 (volume : Measure (T d))

def complexify (f : H d) : CH d := Complex.ofRealCLM.compLp f

theorem coeFn_complexify (f : H d) :
    ∀ᵐ x : T d, complexify f x = ↑(f x) :=
  Complex.ofRealCLM.coeFn_compLp f

theorem complexify_inner (f g : H d) :
    ⟪complexify f, complexify g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexify f, coeFn_complexify g] with x hf hg
  rw [hf, hg, Real.inner_apply, RCLike.inner_apply,
    Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

theorem coeFn_basis (k : Fin d → ℤ) :
    ∀ᵐ x : T d, mFourierBasis k x = mFourier k x := by
  have he : mFourierBasis k = mFourierLp 2 k := by
    simp [mFourierBasis]
  rw [he]
  exact coeFn_mFourierLp 2 k

theorem basis_split (k : Fin d → ℤ) :
    mFourierBasis k = complexify (mode k false) + Complex.I • complexify (mode k true) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_basis k, Lp.coeFn_add (complexify (mode k false))
    (Complex.I • complexify (mode k true)), Lp.coeFn_smul Complex.I (complexify (mode k true)),
    coeFn_complexify (mode k false), coeFn_complexify (mode k true), coeFn_mode k false,
    coeFn_mode k true] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul, h₄, h₅,
    h₆, h₇, Bool.false_eq_true, ite_false, ite_true, mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

theorem basis_neg_split (k : Fin d → ℤ) :
    mFourierBasis (-k) = complexify (mode k false) - Complex.I • complexify (mode k true) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_basis (-k), Lp.coeFn_sub (complexify (mode k false))
    (Complex.I • complexify (mode k true)), Lp.coeFn_smul Complex.I (complexify (mode k true)),
    coeFn_complexify (mode k false), coeFn_complexify (mode k true), coeFn_mode k false,
    coeFn_mode k true] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, Pi.sub_apply, h₃, Pi.smul_apply, smul_eq_mul, h₄, h₅,
    h₆, h₇, Bool.false_eq_true, ite_false, ite_true, mul_comm Complex.I, mFourier_neg]
  apply Complex.ext <;> simp

theorem basis_complexify_inner (f : H d) (k : Fin d → ℤ) :
    ⟪mFourierBasis k, complexify f⟫_ℂ =
      (⟪f, mode k false⟫_ℝ : ℂ) - (⟪f, mode k true⟫_ℝ : ℂ) * Complex.I := by
  rw [basis_split, inner_add_left, inner_smul_left, complexify_inner, complexify_inner,
    real_inner_comm f, real_inner_comm f, Complex.conj_I]
  ring

theorem coeff_real (f : H d) (k : Fin d → ℤ) :
    mFourierCoeff (fun x => (f x : ℂ)) k =
      (⟪f, mode k false⟫_ℝ : ℂ) - (⟪f, mode k true⟫_ℝ : ℂ) * Complex.I := by
  rw [← basis_complexify_inner, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
  unfold mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexify f] with x hx
  rw [hx]

theorem mode_orthogonal (k l : Fin d → ℤ) (b c : Bool) (h : k ≠ l) (h' : k ≠ -l) :
    ⟪mode k b, mode l c⟫_ℝ = 0 := by
  have h₁ := mFourierBasis.orthonormal.inner_eq_zero h
  have h₂ := mFourierBasis.orthonormal.inner_eq_zero h'
  rw [basis_split l, inner_add_right, inner_smul_right] at h₁
  rw [basis_neg_split l, inner_sub_right, inner_smul_right] at h₂
  have hc : ⟪mFourierBasis k, complexify (mode l c)⟫_ℂ = 0 := by
    cases c
    · linear_combination h₁ / 2 + h₂ / 2
    · apply (mul_eq_zero.mp (show Complex.I * _ = 0 from ?_)).resolve_left Complex.I_ne_zero
      linear_combination h₁ / 2 - h₂ / 2
  rw [basis_complexify_inner] at hc
  rw [real_inner_comm]
  cases b
  · simpa using congrArg Complex.re hc
  · simpa using congrArg Complex.im hc

/-- Real scalar fields with frequencies in the specified set. -/
def modes (s : Set (Fin d → ℤ)) : Submodule ℝ (H d) :=
  (Submodule.span ℝ {v | ∃ k ∈ s, ∃ b, v = mode k b}).topologicalClosure

theorem mem_modes {s : Set (Fin d → ℤ)} {f : H d}
    (h : ∀ k b, k ∉ s → ⟪f, mode k b⟫_ℝ = 0) : f ∈ modes s := by
  rw [modes, ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
  intro g hg
  apply Complex.ofReal_eq_zero.mp
  rw [← complexify_inner, ← mFourierBasis.tsum_inner_mul_inner]
  refine (tsum_congr ?_).trans (show (∑' _ : Fin d → ℤ, (0:ℂ)) = 0 from tsum_zero)
  intro k
  by_cases hks : k ∈ s
  · have hgk (b : Bool) : ⟪g, mode k b⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hg _ (Submodule.subset_span ⟨k, hks, b, rfl⟩)
    rw [basis_complexify_inner g, hgk, hgk]
    simp
  · rw [← inner_conj_symm, basis_complexify_inner f, h _ _ hks, h _ _ hks]
    simp

end Milton.Transport
