import Milton.Defs.P7
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Fourier pairing and reciprocity in the periodic plane

A scalar constitutive law gives a symmetric tensor by bilinear reciprocity.
One explicit solution per load then determines the output of every solution.
These identities also hold in nonsquare reciprocal coordinates.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

abbrev Freq := Fin 2 → ℤ

theorem coeff_integral (k : Freq) (u : H) :
    coeff k u = ∫ x : T, (mFourier (-k)) x * u x := by
  rw [coeff, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 k] with x hx
  rw [hx, RCLike.inner_apply', mFourier_neg]

theorem coeff_zero (u : H) : coeff 0 u = ∫ x : T, u x := by
  simp [coeff_integral, mFourier_zero]

theorem coeff_add (k : Freq) (u v : H) :
    coeff k (u + v) = coeff k u + coeff k v := by
  simp only [coeff, inner_add_right]

theorem coeff_sub (k : Freq) (u v : H) :
    coeff k (u - v) = coeff k u - coeff k v := by
  simp only [coeff, inner_sub_right]

theorem coeff_smul (k : Freq) (c : ℂ) (u : H) :
    coeff k (c • u) = c * coeff k u := by
  simp only [coeff, inner_smul_right]

theorem coeff_const (k : Freq) (c : ℂ) :
    coeff k (Lp.const 2 (volume : Measure T) c) = if k = 0 then c else 0 := by
  have h : Lp.const 2 (volume : Measure T) c = c • mFourierLp 2 (0 : Freq) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (volume : Measure T) c,
      Lp.coeFn_smul c (mFourierLp 2 (0 : Freq)), coeFn_mFourierLp 2 (0 : Freq)]
      with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, mFourier_zero]
    simp
  rw [h, coeff_smul, coeff, orthonormal_iff_ite.mp orthonormal_mFourier]
  split <;> simp

theorem coeff_basis (k : Freq) (u : H) :
    coeff k u = ⟪mFourierBasis k, u⟫_ℂ := by
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
  simpa only [mFourierCoeff, smul_eq_mul] using coeff_integral k u

theorem coeff_star (k : Freq) (u : H) : conj (coeff k (star u)) = coeff (-k) u := by
  rw [coeff_integral, coeff_integral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u] with x hx
  rw [hx, Pi.star_apply, Complex.star_def, map_mul, starRingEnd_self_apply,
    ← mFourier_neg]

theorem coeff_parseval (u v : H) :
    HasSum (fun k => conj (coeff k u) * coeff k v) ⟪u, v⟫_ℂ := by
  apply (mFourierBasis.hasSum_inner_mul_inner u v).congr_fun
  intro k
  rw [coeff_basis, coeff_basis, inner_conj_symm]

theorem coeff_bilinear (u v : H) :
    HasSum (fun k => coeff (-k) u * coeff k v) ⟪star u, v⟫_ℂ := by
  apply (coeff_parseval (star u) v).congr_fun
  intro k
  rw [coeff_star]

theorem wave_ne (A : Reciprocal) {k : Freq} (hk : k ≠ 0) :
    wave A k 0 ≠ 0 ∨ wave A k 1 ≠ 0 := by
  by_contra! h
  have he : A (fun i => (k i : ℝ)) = 0 := by
    funext i
    fin_cases i
    · exact Complex.ofReal_eq_zero.mp h.1
    · exact Complex.ofReal_eq_zero.mp h.2
  rw [map_eq_zero_iff A A.injective] at he
  apply hk
  funext i
  simpa only [Pi.zero_apply, Int.cast_eq_zero] using congrFun he i

theorem wave_neg (A : Reciprocal) (k : Freq) (i : Fin 2) :
    wave A (-k) i = -wave A k i := by
  have he : (fun i => ((-k) i : ℝ)) = -(fun i => (k i : ℝ)) := by
    funext i
    simp
  unfold wave
  rw [he, map_neg, Pi.neg_apply, Complex.ofReal_neg]

theorem wave_conj (A : Reciprocal) (k : Freq) (i : Fin 2) :
    conj (wave A k i) = wave A k i := by
  simp [wave]

theorem power_pairing {A : Reciprocal} {E J : W} (hE : CurlFree A E) (hJ : DivFree A J) :
    ⟪star (E 0), J 0⟫_ℂ + ⟪star (E 1), J 1⟫_ℂ =
      mean E 0 * mean J 0 + mean E 1 * mean J 1 := by
  let f : Freq → ℂ := fun k =>
    coeff (-k) (E 0) * coeff k (J 0) + coeff (-k) (E 1) * coeff k (J 1)
  have hsum : HasSum f (⟪star (E 0), J 0⟫_ℂ + ⟪star (E 1), J 1⟫_ℂ) :=
    (coeff_bilinear (E 0) (J 0)).add (coeff_bilinear (E 1) (J 1))
  have hzero : ∀ k, k ≠ 0 → f k = 0 := by
    intro k hk
    have hc := hE (-k)
    rw [wave_neg, wave_neg, neg_mul, neg_mul, neg_inj] at hc
    have hd := hJ k
    dsimp [f]
    rcases wave_ne A hk with h | h
    · apply mul_left_cancel₀ h
      linear_combination coeff k (J 1) * hc + coeff (-k) (E 0) * hd
    · apply mul_left_cancel₀ h
      linear_combination -coeff k (J 0) * hc + coeff (-k) (E 1) * hd
  simpa only [f, neg_zero, coeff_zero, mean] using hsum.unique (hasSum_single 0 hzero)

/-- Cross-testing the two fluxes uses the scalar phase law at the same points. -/
theorem reciprocal {A : Reciprocal} {s : Set T} {p q : ℂ} {e f : Load} {E J F K : W}
    (h : Solves A s p q e E J) (g : Solves A s p q f F K) :
    e 0 * mean K 0 + e 1 * mean K 1 = f 0 * mean J 0 + f 1 * mean J 1 := by
  have he : ∀ i, ⟪star (E i), K i⟫_ℂ = ⟪star (F i), J i⟫_ℂ := by
    intro i
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.2.2.2 i, g.2.2.2 i, Lp.coeFn_star (E i), Lp.coeFn_star (F i)]
      with x hJ hK hE hF
    rw [RCLike.inner_apply, RCLike.inner_apply, hJ, hK, hE, hF,
      Pi.star_apply, Pi.star_apply, Complex.star_def, starRingEnd_self_apply,
      starRingEnd_self_apply]
    ring
  rw [← h.1, ← g.1, ← power_pairing h.2.1 g.2.2.1, ← power_pairing g.2.1 h.2.2.1,
    he, he]

theorem Effective.symmetric {A : Reciprocal} {s : Set T} {p q : ℂ} {Z : Tensor}
    (h : Effective A s p q Z) : Z 0 1 = Z 1 0 := by
  obtain ⟨⟨E, J, hE⟩, hj⟩ := h ![1, 0]
  obtain ⟨⟨F, K, hF⟩, hk⟩ := h ![0, 1]
  have he := reciprocal hE hF
  rw [hj E J hE, hk F K hF] at he
  simpa [act] using he

theorem effective_scalar {A : Reciprocal} {s : Set T} {p q z : ℂ}
    (h : ∀ e, ∃ E J, Solves A s p q e E J ∧ ∀ i, mean J i = z * e i) :
    Effective A s p q (scalar z) := by
  intro e
  constructor
  · obtain ⟨E, J, hE, _⟩ := h e
    exact ⟨E, J, hE⟩
  intro E J hE
  funext i
  obtain ⟨F, K, hF, hK⟩ := h (fun j => if j = i then 1 else 0)
  have he := reciprocal hF hE
  rw [hK, hK] at he
  fin_cases i <;> simpa [act, scalar, mul_comm] using he

end Milton.P7
