import Milton.P11.ProfileCut
import Milton.P11.Profiles

/-!
A common set of fibres for the displacement and the Airy fields. Normalize
the smooth cutoff by the curvature bound before changing the curvature.
Equality of the full jets on the closed rays follows by continuity there.
-/
noncomputable section
namespace Milton.P11

open Set Filter Topology
open scoped ContDiff

private theorem scaled_deriv (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (fun x => a*f x) = (fun x => a*deriv f x) := by
  funext t
  exact (((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.const_mul a).deriv

private theorem scaled_deriv₂ (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (fun x => a*f x)) = (fun x => a*deriv (deriv f) x) := by
  rw [scaled_deriv a hf,scaled_deriv a (contDiff_infty_iff_deriv.mp hf).2]

/-- No hidden endpoint error. Smooth functions that agree on the two
closed exterior rays have equal curvatures even at the endpoints. -/
private theorem same_curvature {a d : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, x ∉ Ioo a d → f x = g x) (x : ℝ) (hx : x ∉ Ioo a d) :
    deriv (deriv f) x = deriv (deriv g) x := by
  have hc : IsClosed {t | deriv (deriv f) t = deriv (deriv g) t} :=
    isClosed_eq ((contDiff_infty_iff_deriv.mp hf).2.continuous_deriv (by simp))
      ((contDiff_infty_iff_deriv.mp hg).2.continuous_deriv (by simp))
  by_cases hl : x ≤ a
  · have hs : Iio a ⊆ {t | deriv (deriv f) t = deriv (deriv g) t} := by
      intro t ht
      have h : f =ᶠ[𝓝 t] g := by
        filter_upwards [gt_mem_nhds (show t < a from ht)] with u hu
        exact he u (fun hh => (not_lt.mpr hu.le) hh.1)
      exact h.deriv.deriv_eq
    exact (closure_minimal hs hc) (show x ∈ closure (Iio a) by rw [closure_Iio]; exact hl)
  · have hr : d ≤ x := not_lt.mp (fun h => hx ⟨not_le.mp hl,h⟩)
    have hs : Ioi d ⊆ {t | deriv (deriv f) t = deriv (deriv g) t} := by
      intro t ht
      have h : f =ᶠ[𝓝 t] g := by
        filter_upwards [lt_mem_nhds (show d < t from ht)] with u hu
        exact he u (fun hh => (not_lt.mpr hu.le) hh.2)
      exact h.deriv.deriv_eq
    exact (closure_minimal hs hc) (show x ∈ closure (Ioi d) by rw [closure_Ioi]; exact hr)

/-- Each Airy trace keeps both affine tails for every index. At every
parameter outside S its curvature is eventually zero. The same S admits
arbitrarily small smooth displacement profiles with derivative one on S. -/
theorem scaled_profiles :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1/1000 →
      ∃ (S : Set ℝ) (h g : ℕ → ℝ → ℝ),
        (∀ j, ContDiff ℝ ∞ (h j)) ∧
        (∀ j t, |h j t| ≤ 1 / ((j : ℝ) + 1)) ∧
        (∀ j t, t ∈ S → deriv (h j) t = 1) ∧
        (∀ j, ContDiff ℝ ∞ (g j)) ∧
        (∀ j t, 1-100*b ≤ t → g j t = 1/6 + (2/3)*(t-1)) ∧
        (∀ j t, t ≤ -1+100*b → g j t = 1/6 - (2/3)*(t+1)) ∧
        (∀ j t, |t| ≤ 1+40*b → |g j t - quartic t| ≤ C*b^2) ∧
        (∀ j t, |t| ≤ 1+40*b → |deriv (g j) t - (t^3+3*t)/6| ≤ C*b) ∧
        (∀ j t, |deriv (deriv (g j)) t| ≤ C) ∧
        (∀ j t, t ∉ Set.Ioo (-1+100*b) (1-100*b) → deriv (deriv (g j)) t = 0) ∧
        (∀ t, t ∉ S → ∀ᶠ j in atTop, deriv (deriv (g j)) t = 0) := by
  obtain ⟨A,hA,hcut⟩ := profile_cut
  obtain ⟨K,hK,hprof⟩ := profiles
  have hA₀ : 0 < A := by linarith
  have hAK : 0 ≤ A*K := mul_nonneg hA₀.le (by linarith)
  refine ⟨A*K + 2*A, by linarith, ?_⟩
  intro b hb hb'
  obtain ⟨f,hf,hr,hl,hf₀,hf₁,hf₂,hout⟩ := hcut b hb hb'
  obtain ⟨S,h,hh,hh₀,hh₁,hS⟩ := hprof (-1+100*b) (1-100*b) (b^2)
    (by linarith) (by linarith) (pow_pos hb 2)
  have hu : ContDiff ℝ ∞ (fun t => A⁻¹*f t) := contDiff_const.mul hf
  obtain ⟨u,hs,he,h₀,h₁,h₂,hz⟩ := hS _ hu
    (by
      rw [scaled_deriv₂ _ hf]
      intro t ht
      simp only [hout t ht,mul_zero])
    (by
      rw [scaled_deriv₂ _ hf]
      intro t
      rw [abs_mul,abs_inv,abs_of_pos hA₀]
      exact (inv_mul_le_iff₀ hA₀).mpr (by simpa using hf₂ t))
  let g (j : ℕ) (t : ℝ) := A*u j t
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := contDiff_const.mul (hs j)
  have agrees (j : ℕ) (t : ℝ) (ht : t ∉ Ioo (-1+100*b) (1-100*b)) :
      g j t = f t := by
    unfold g
    rw [he j t ht,←mul_assoc,mul_inv_cancel₀ hA₀.ne',one_mul]
  have rescale {x y : ℝ} (hxy : |x - A⁻¹*y| ≤ b^2) : |A*x - y| ≤ A*b^2 := by
    have ha : A*x - y = A*(x-A⁻¹*y) := by
      rw [mul_sub,←mul_assoc,mul_inv_cancel₀ hA₀.ne',one_mul]
    rw [ha,abs_mul,abs_of_pos hA₀]
    exact mul_le_mul_of_nonneg_left hxy hA₀.le
  refine ⟨S,h,g,hh,hh₀,hh₁,hg,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j t ht
    exact (agrees j t (fun m => (not_lt.mpr ht) m.2)).trans (hr t ht)
  · intro j t ht
    exact (agrees j t (fun m => (not_lt.mpr ht) m.1)).trans (hl t ht)
  · intro j t ht
    refine (abs_sub_le (g j t) (f t) (quartic t)).trans ?_
    have h₃ : |g j t - f t| ≤ A*b^2 := rescale (h₀ j t)
    exact (add_le_add h₃ (hf₀ t ht)).trans (by
      nlinarith [mul_nonneg hAK (sq_nonneg b)])
  · intro j t ht
    refine (abs_sub_le (deriv (g j) t) (deriv f t) _).trans ?_
    have h₃ : |deriv (g j) t - deriv f t| ≤ A*b^2 := by
      unfold g
      rw [scaled_deriv _ (hs j)]
      apply rescale
      have h₄ := h₁ j t
      rw [scaled_deriv _ hf] at h₄
      exact h₄
    have hb₂ : b^2 ≤ b := by nlinarith
    exact (add_le_add h₃ (hf₁ t ht)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hb₂ hA₀.le, mul_nonneg hAK hb.le])
  · intro j t
    unfold g
    rw [scaled_deriv₂ _ (hs j),abs_mul,abs_of_pos hA₀]
    exact (mul_le_mul_of_nonneg_left (h₂ j t) hA₀.le).trans (by linarith)
  · intro j t ht
    exact (same_curvature (hg j) hf (agrees j) t ht).trans (hout t ht)
  · intro t ht
    filter_upwards [hz t ht] with j hj
    unfold g
    simp only [scaled_deriv₂ _ (hs j), hj, mul_zero]

end Milton.P11

