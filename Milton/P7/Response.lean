import Milton.P7.DiscreteFourier
import Milton.P7.Disk

/-!
# The effective tensor from the two contact problems

For a Hessian D, the columns of tr(D)I − D have zero divergence. Build
the electric field from the two Hessians and the current from these
complementary matrices. Only almost-everywhere identities enter the
phase matching, including near accumulation of the holes.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory
open scoped Classical

private def uniform (e : Load) : W := fun i => Lp.const 2 (volume : Measure T) (e i)

private def action (D : Fin 2 → W) (e : Load) : W := e 0 • D 0 + e 1 • D 1

private def complementary (D : Fin 2 → W) (e : Load) : W :=
  fun i => e i • (D 0 0 + D 1 1) - action D e i

private def amplitude (σ : ℂ) : ℂ := 1 + σ * (9/34)

private def electric (U V : Fin 2 → W) (σ τ : ℂ) (e : Load) : W :=
  uniform e + σ • action U e - (amplitude σ * τ) • action V e

private def current (U V : Fin 2 → W) (p q z σ τ : ℂ) (e : Load) : W :=
  z • uniform e - (q * σ) • complementary U e + (amplitude σ * p * τ) • complementary V e

private theorem IsHess.action_zero {D : Fin 2 → W} (hD : IsHess D) (e : Load) (i : Fin 2) :
    coeff 0 (action D e i) = 0 := by
  simp [action, coeff_add, coeff_smul, hD.zero]

private theorem IsHess.comp_zero {D : Fin 2 → W} (hD : IsHess D) (e : Load) (i : Fin 2) :
    coeff 0 (complementary D e i) = 0 := by
  simp [complementary, coeff_add, coeff_sub, coeff_smul, hD.zero, hD.action_zero]

private theorem IsHess.action_curl {D : Fin 2 → W} (hD : IsHess D) (e : Load) :
    CurlFree (LinearEquiv.refl ℝ _) (action D e) := by
  intro k
  simp only [action, Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul]
  linear_combination e 0 * hD.curl 0 k + e 1 * hD.curl 1 k

private theorem IsHess.comp_div {D : Fin 2 → W} (hD : IsHess D) (e : Load) :
    DivFree (LinearEquiv.refl ℝ _) (complementary D e) := by
  intro k
  have h₀ := hD.curl 0 k
  have h₁ := hD.curl 1 k
  simp only [complementary, action, Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul,
    coeff_sub, hD.1] at *
  linear_combination e 0 * h₁ - e 1 * h₀

private theorem electric_mean {U V : Fin 2 → W} (hu : IsHess U) (hv : IsHess V)
    (σ τ : ℂ) (e : Load) : mean (electric U V σ τ e) = e := by
  funext i
  rw [mean, ← coeff_zero]
  simp [electric, coeff_sub, coeff_add, coeff_smul, uniform, coeff_const,
    hu.action_zero, hv.action_zero]

private theorem current_mean {U V : Fin 2 → W} (hu : IsHess U) (hv : IsHess V)
    (p q z σ τ : ℂ) (e : Load) (i : Fin 2) : mean (current U V p q z σ τ e) i = z * e i := by
  rw [mean, ← coeff_zero]
  simp [current, coeff_sub, coeff_add, coeff_smul, uniform, coeff_const, hu.comp_zero, hv.comp_zero]

private theorem electric_curl {U V : Fin 2 → W} (hu : IsHess U) (hv : IsHess V)
    (σ τ : ℂ) (e : Load) : CurlFree (LinearEquiv.refl ℝ _) (electric U V σ τ e) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, wave]
  simp only [electric, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, uniform, coeff_sub, coeff_add,
    coeff_smul, coeff_const, ite_eq_right hk]
  linear_combination σ * hu.action_curl e k - (amplitude σ * τ) * hv.action_curl e k

private theorem current_div {U V : Fin 2 → W} (hu : IsHess U) (hv : IsHess V)
    (p q z σ τ : ℂ) (e : Load) :
    DivFree (LinearEquiv.refl ℝ _) (current U V p q z σ τ e) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, wave]
  simp only [current, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, uniform, coeff_sub, coeff_add,
    coeff_smul, coeff_const, ite_eq_right hk]
  linear_combination -(q * σ) * hu.comp_div e k + (amplitude σ * p * τ) * hv.comp_div e k

private def val (D : Fin 2 → W) (e : Load) (i : Fin 2) (x : T) : ℂ :=
  e 0 * (D 0 i) x + e 1 * (D 1 i) x

private theorem isoAt.val_eq {D : Fin 2 → W} {x : T} {z : ℂ} (h : isoAt D x z)
    (e : Load) (i : Fin 2) : val D e i x = e i * z := by
  fin_cases i <;> simp [val, h _ _]

private theorem isoAt.tr_eq {D : Fin 2 → W} {x : T} {z : ℂ} (h : isoAt D x z) :
    trAt D x = 2 * z := by
  simp [trAt, h _ _, two_mul]

private theorem action_value (D : Fin 2 → W) (e : Load) (i : Fin 2) :
    ∀ᵐ x : T, (action D e i) x = val D e i x := by
  filter_upwards [Lp.coeFn_add (e 0 • D 0 i) (e 1 • D 1 i),
    Lp.coeFn_smul (e 0) (D 0 i), Lp.coeFn_smul (e 1) (D 1 i)] with x ha h₀ h₁
  simp only [action, Pi.add_apply, Pi.smul_apply, ha, h₀, h₁, smul_eq_mul, val]

private theorem comp_value (D : Fin 2 → W) (e : Load) (i : Fin 2) :
    ∀ᵐ x : T, (complementary D e i) x = e i * trAt D x - val D e i x := by
  filter_upwards [Lp.coeFn_sub (e i • (D 0 0 + D 1 1)) (action D e i),
    Lp.coeFn_smul (e i) (D 0 0 + D 1 1), Lp.coeFn_add (D 0 0) (D 1 1),
    action_value D e i] with x ha hb hc hd
  simp only [complementary, ha, hb, hc, hd, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, trAt]

private theorem electric_value (U V : Fin 2 → W) (σ τ : ℂ) (e : Load) (i : Fin 2) :
    ∀ᵐ x : T, (electric U V σ τ e i) x =
      e i + σ * val U e i x - amplitude σ * τ * val V e i x := by
  filter_upwards [Lp.coeFn_sub (uniform e i + σ • action U e i)
      ((amplitude σ * τ) • action V e i), Lp.coeFn_add (uniform e i) (σ • action U e i),
    Lp.coeFn_const 2 (volume : Measure T) (e i), Lp.coeFn_smul σ (action U e i),
    Lp.coeFn_smul (amplitude σ * τ) (action V e i), action_value U e i,
    action_value V e i] with x ha hb hc hd he hf hg
  simp only [electric, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ha, hb, hd, he, hf, hg,
    smul_eq_mul]
  simp only [uniform, hc, Function.const_apply]

private theorem current_value (U V : Fin 2 → W) (p q z σ τ : ℂ) (e : Load) (i : Fin 2) :
    ∀ᵐ x : T, (current U V p q z σ τ e i) x =
      z * e i - q * σ * (e i * trAt U x - val U e i x) +
        amplitude σ * p * τ * (e i * trAt V x - val V e i x) := by
  filter_upwards [Lp.coeFn_add (z • uniform e i - (q * σ) • complementary U e i)
      ((amplitude σ * p * τ) • complementary V e i), Lp.coeFn_sub (z • uniform e i)
      ((q * σ) • complementary U e i), Lp.coeFn_smul z (uniform e i),
    Lp.coeFn_const 2 (volume : Measure T) (e i),
    Lp.coeFn_smul (q * σ) (complementary U e i),
    Lp.coeFn_smul (amplitude σ * p * τ) (complementary V e i), comp_value U e i,
    comp_value V e i] with x ha hb hc hd he hf hg hh
  simp only [current, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ha, hb, hc, he, hf, hg, hh,
    smul_eq_mul]
  simp only [uniform, hd, Function.const_apply]

private theorem matching_phase {s O : Set T} {U V : Fin 2 → W} {p q z σ τ k : ℂ}
    (h : Contacts s O U V) (m : Matching p q z σ τ k) (e : Load) (i : Fin 2) :
    ∀ᵐ x : T, (current U V p q z σ τ e i) x =
      (if x ∈ s then p else q) * (electric U V σ τ e i) x := by

  filter_upwards [h.filled, h.exterior, h.shell, h.cavities,
    current_value U V p q z σ τ e i, electric_value U V σ τ e i]
    with x hf ho hs hc hj he
  rw [hj, he]
  unfold amplitude
  by_cases hx : x ∈ O
  · rw [(hf hx).val_eq, (hf hx).tr_eq]
    by_cases hy : x ∈ s
    · rw [ite_eq_left hy, hs hy]
      linear_combination e i * m.body + e i * (1 + σ * (9/34)) * m.shell
    · rw [ite_eq_right hy, (hc hx hy).val_eq, (hc hx hy).tr_eq]
      linear_combination e i * m.body + e i * (1 + σ * (9/34)) * m.cavity
  · rw [ite_eq_right (mt (@h.sub x) hx), (ho hx).1, (ho hx).2.val_eq, (ho hx).2.tr_eq]
    linear_combination e i * m.outside

theorem Contacts.effective {s O : Set T} {U V : Fin 2 → W} {p q z σ τ k : ℂ}
    (h : Contacts s O U V) (m : Matching p q z σ τ k) :
    Effective (LinearEquiv.refl ℝ _) s p q (scalar z) := by
  apply effective_scalar
  intro e
  exact ⟨electric U V σ τ e, current U V p q z σ τ e,
    ⟨electric_mean h.u h.v σ τ e, electric_curl h.u h.v σ τ e, current_div h.u h.v p q z σ τ e,
      matching_phase h m e⟩, current_mean h.u h.v p q z σ τ e⟩

theorem Contacts.diskLaw {s O : Set T} {U V : Fin 2 → W}
    (h : Contacts s O U V) : DiskLaw s := by
  intro p q hp
  obtain ⟨σ, τ, k, hm⟩ := disk_matching hp
  exact ⟨(coat_safe hp).1, (coat_safe hp).2, h.effective hm⟩

theorem DiskLaw.benchmark {s : Set T} (h : DiskLaw s) :
    Effective (LinearEquiv.refl ℝ _) s metal host (scalar (4 * Complex.I)) := by
  rw [← benchmark_disk]
  exact (h metal host benchmark_admissible).2.2

end Milton.P7
