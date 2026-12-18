import Milton.P7.Fields

/-!
# A sharp inequality on circular components

At nonzero reciprocal frequencies, the two circular components of a
gradient differ by a phase. The perpendicular modes of current have the
opposite sign. Parseval and Cauchy-Schwarz on one phase then give an
inequality involving only the mean field and the mean current.
-/

noncomputable section
namespace Milton.P7
namespace Polar

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

/-- Circular components use s = −i and s = i. -/
def circ (s : ℂ) (e : Load) : ℂ := e 0 + s * e 1

def a (s : ℂ) (e j : Load) : ℂ := (host⁻¹ * circ s j + circ s e) / 2
def v (s : ℂ) (e j : Load) : ℂ := (host⁻¹ * circ s j - circ s e) / 2

def B (e j : Load) : ℂ := conj (v (-I) e j) * a (-I) e j - conj (a I e j) * v I e j

def deficit (e j : Load) : ℝ := (B e j).re / 7 - (B e j).im - normSq (v (-I) e j)

private def spin (s : ℂ) (E : W) : H := E 0 + s • E 1

def A (s : ℂ) (E J : W) : H := (1/2 : ℂ) • (host⁻¹ • spin s J + spin s E)
def V (s : ℂ) (E J : W) : H := (1/2 : ℂ) • (host⁻¹ • spin s J - spin s E)

def mode (k : Freq) (E : W) : Load := fun i => coeff k (E i)

def point (x : T) (E : W) : Load := fun i => (E i) x

theorem coeff_A (s : ℂ) (E J : W) (k : Freq) :
    coeff k (A s E J) = a s (mode k E) (mode k J) := by
  simp only [A, a, mode, circ, spin, coeff_add, coeff_smul]
  ring

theorem coeff_V (s : ℂ) (E J : W) (k : Freq) :
    coeff k (V s E J) = v s (mode k E) (mode k J) := by
  simp only [V, v, mode, circ, spin, coeff_sub, coeff_add, coeff_smul]
  ring

private theorem spin_value (s : ℂ) (E : W) :
    ∀ᵐ x : T, spin s E x = circ s (point x E) := by
  filter_upwards [Lp.coeFn_add (E 0) (s • E 1), Lp.coeFn_smul s (E 1)] with x h₁ h₂
  simp only [spin, h₁, h₂, Pi.add_apply, Pi.smul_apply, point, circ, smul_eq_mul]

theorem A_value (s : ℂ) (E J : W) :
    ∀ᵐ x : T, A s E J x = a s (point x E) (point x J) := by
  filter_upwards [Lp.coeFn_smul (1/2 : ℂ) (host⁻¹ • spin s J + spin s E),
    Lp.coeFn_add (host⁻¹ • spin s J) (spin s E), Lp.coeFn_smul host⁻¹ (spin s J),
    spin_value s E, spin_value s J] with x h₁ h₂ h₃ h₄ h₅
  simp only [A, h₁, h₂, h₃, h₄, h₅, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a]
  ring

theorem V_value (s : ℂ) (E J : W) :
    ∀ᵐ x : T, V s E J x = v s (point x E) (point x J) := by
  filter_upwards [Lp.coeFn_smul (1/2 : ℂ) (host⁻¹ • spin s J - spin s E),
    Lp.coeFn_sub (host⁻¹ • spin s J) (spin s E), Lp.coeFn_smul host⁻¹ (spin s J),
    spin_value s E, spin_value s J] with x h₁ h₂ h₃ h₄ h₅
  simp only [V, h₁, h₂, h₃, h₄, h₅, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v]
  ring

theorem host_ne : host ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [host] at he

theorem phase_rule {S : Set T} {L : Reciprocal} {E J : W} {e : Load}
    (hs : Solves L S metal host e E J) (s : ℂ) :
    ∀ᵐ x : T, (x ∈ S → A s E J x = (7-I)/8 * V s E J x) ∧
      (x ∉ S → V s E J x = 0) := by
  filter_upwards [hs.2.2.2 0, hs.2.2.2 1, A_value s E J, V_value s E J]
    with x h₀ h₁ ha hv
  rw [ha, hv]
  constructor
  · intro hx
    rw [ite_eq_left hx] at h₀ h₁
    simp only [a, v, circ, point, h₀, h₁]
    field_simp [host_ne]
    unfold metal host
    ring
  · intro hx
    rw [ite_eq_right hx] at h₀ h₁
    simp only [v, circ, point, h₀, h₁]
    field_simp [host_ne]
    ring

private theorem local_inner {S : Set T} {L : Reciprocal} {E J : W} {e : Load}
    (hs : Solves L S metal host e E J) (s : ℂ) :
    ⟪V s E J, A s E J⟫_ℂ = (7-I)/8 * (‖V s E J‖ : ℂ)^2 := by
  have he : ⟪V s E J, A s E J⟫_ℂ = ⟪V s E J, ((7-I)/8) • V s E J⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [phase_rule hs s, Lp.coeFn_smul ((7-I)/8) (V s E J)] with x hx hv
    by_cases h : x ∈ S
    · rw [hx.1 h, hv, Pi.smul_apply, smul_eq_mul]
    · simp [hx.2 h]
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

theorem mode_pair {x y : ℂ} (hx : conj x = x) (hy : conj y = y)
    (hne : x ≠ 0 ∨ y ≠ 0) {e j : Load}
    (he : x * e 1 = y * e 0) (hj : x * j 0 + y * j 1 = 0) :
    conj (v (-I) e j) * a (-I) e j = conj (a I e j) * v I e j := by
  let l := x + I*y
  let r := x - I*y
  have h₁ : conj l = r := by simp [l, r, hx, hy, sub_eq_add_neg]
  have h₂ : conj r = l := by rw [← h₁, starRingEnd_self_apply]
  have hl : l ≠ 0 := by
    intro h
    have h' : r = 0 := by rw [← h₁, h, map_zero]
    dsimp [l, r] at h h'
    rcases hne with hn | hn
    · apply hn
      linear_combination (h + h') / 2
    · apply hn
      apply mul_left_cancel₀ I_ne_zero
      linear_combination (h - h') / 2
  have hc : l * circ (-I) e = r * circ I e := by
    dsimp [l, r, circ]
    linear_combination -(2*I) * he
  have hd : l * circ (-I) j = -(r * circ I j) := by
    dsimp [l, r, circ]
    linear_combination 2*hj - 2*y*j 1*I_sq
  have ha : l * a (-I) e j = -(r * v I e j) := by
    unfold a v
    linear_combination (host⁻¹ * hd + hc) / 2
  have hv : l * v (-I) e j = -(r * a I e j) := by
    unfold a v
    linear_combination (host⁻¹ * hd - hc) / 2
  apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hl) hl)
  rw [mul_mul_mul_comm, ← map_mul, hv, ha, map_neg, map_mul, h₂, h₁]
  ring

theorem mode_mean (E : W) : mode 0 E = mean E := by
  funext i
  exact coeff_zero _

theorem balance {S : Set T} {L : Reciprocal} {E J : W} {e : Load}
    (hs : Solves L S metal host e E J) :
    B e (mean J) = (7-I)/8 * (‖V (-I) E J‖ : ℂ)^2 - (7+I)/8 * (‖V I E J‖ : ℂ)^2 := by
  let f : Freq → ℂ := fun k =>
    conj (coeff k (V (-I) E J)) * coeff k (A (-I) E J) -
      conj (coeff k (A I E J)) * coeff k (V I E J)
  have hsum : HasSum f (⟪V (-I) E J, A (-I) E J⟫_ℂ - ⟪A I E J, V I E J⟫_ℂ) :=
    (coeff_parseval _ _).sub (coeff_parseval _ _)
  have hz : ∀ k, k ≠ 0 → f k = 0 := by
    intro k hk
    dsimp [f]
    rw [coeff_V, coeff_A, coeff_A, coeff_V, sub_eq_zero]
    exact mode_pair (wave_conj L k 0) (wave_conj L k 1) (wave_ne L hk) (hs.2.1 k)
      (hs.2.2.1 k)
  have he := hsum.unique (hasSum_single 0 hz)
  rw [local_inner hs, ← inner_conj_symm, local_inner hs] at he
  simpa [f, B, coeff_A, coeff_V, mode_mean, hs.1, map_ofNat] using he.symm

private theorem quarter_CS {S : Set T} (hS : MeasurableSet S) (hF : volume.real S = 1/4)
    {u : H} (hu : ∀ᵐ x : T, x ∉ S → u x = 0) :
    normSq (coeff 0 u) ≤ ‖u‖^2/4 := by
  let χ : H := indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℂ)
  have hχ : ⇑χ =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have he : ⟪χ, u⟫_ℂ = coeff 0 u := by
    rw [coeff_zero, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hχ] with x hx hc
    by_cases h : x ∈ S
    · simp [RCLike.inner_apply, hc, h]
    · simp [hx h]
  have hn : ‖χ‖ ^ 2 = 1/4 := by
    dsimp [χ]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), hF]
    norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  rw [← he, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (‖χ‖ * ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = _ := by rw [mul_pow, hn]; ring

theorem deficit_nonneg {S : Set T} {L : Reciprocal} {E J : W} {e : Load}
    (hS : MeasurableSet S) (hF : volume.real S = 1/4) (hs : Solves L S metal host e E J) :
    0 ≤ deficit e (mean J) := by
  have hcs := quarter_CS hS hF (u := V (-I) E J) ((phase_rule hs (-I)).mono fun _ h => h.2)
  rw [coeff_V, mode_mean, mode_mean, hs.1] at hcs
  have he : (B e (mean J)).re / 7 - (B e (mean J)).im = ‖V (-I) E J‖^2/4 := by
    rw [balance hs]
    norm_num [sq]
    ring
  rw [deficit, he]
  exact sub_nonneg.mpr hcs

end Polar
end Milton.P7
