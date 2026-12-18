import Milton.P5.Multiplier
import Milton.P5.Axis
import Milton.Common.ModeGradient

/-!
Orient each frequency line once by taking the first component positive
or the upward vertical direction. This makes every sampled symbol even
on the frequency lattice without imposing extra conditions on the data.
-/
noncomputable section
namespace Milton.P5

open Milton.Transport Filter MeasureTheory
open scoped InnerProductSpace Topology Classical Milton.Transport

private def sloped (z : ℝ) : Dir :=
  ⟨fun i => if i = 0 then 1 / Real.sqrt (1+z^2) else z / Real.sqrt (1+z^2), by
    rw [Fin.sum_univ_two]
    have h : 0 < 1+z^2 := by positivity
    norm_num only [ite_true, show (1:Fin 2) ≠ 0 by decide, ite_false]
    rw [div_pow, div_pow, Real.sq_sqrt h.le]
    field_simp⟩

def normal (k : Freq) : Dir :=
  if k 0 = 0 then ⟨ey, by norm_num [ey, Fin.sum_univ_two]⟩
  else sloped ((k 1:ℝ) / k 0)

theorem normal_neg (k : Freq) : normal (-k) = normal k := by
  simp [normal]

theorem freq_factor (k : Freq) :
    ∃ r : ℝ, ∀ i, (k i : ℝ) = r * (normal k).val i := by
  by_cases h : k 0 = 0
  · refine ⟨k 1, ?_⟩
    intro i
    fin_cases i <;> norm_num [normal, ey, h]
  let z := (k 1:ℝ) / k 0
  have h0 : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  have he : normal k = sloped z := by simp [normal,h,z]
  have hp : 0 < Real.sqrt (1+z^2) := by positivity
  refine ⟨(k 0:ℝ) * Real.sqrt (1+z^2), ?_⟩
  intro i
  rw [he]
  fin_cases i
  · change (k 0:ℝ) = (k 0:ℝ)*Real.sqrt (1+z^2)*(1/Real.sqrt (1+z^2))
    field_simp
  · change (k 1:ℝ) = (k 0:ℝ)*Real.sqrt (1+z^2)*(z/Real.sqrt (1+z^2))
    rw [mul_assoc, mul_div_cancel₀ _ hp.ne', show z = (k 1:ℝ) / k 0 from rfl,
      mul_div_cancel₀ _ h0]

theorem normal_zero_iff {k : Freq} (hk : k ≠ 0) (i : Fin 2) :
    (normal k).val i = 0 ↔ k i = 0 := by
  obtain ⟨r,hr⟩ := freq_factor k
  have hn : r ≠ 0 := by
    intro he
    apply hk
    funext j
    have h : (k j : ℝ) = 0 := by rw [hr,he,zero_mul]
    exact Int.cast_eq_zero.mp h
  rw [← Int.cast_eq_zero (α := ℝ), hr, mul_eq_zero, or_iff_right hn]

def sample (a : Symb) (k : Freq) : ℝ := if k = 0 then 0 else a (normal k)

theorem sample_bound (a : Symb) (k : Freq) : |sample a k| ≤ ‖a‖ := by
  unfold sample
  split
  · simp
  · simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm (normal k)

theorem sample_weight (a : Symb) : Weight (sample a) :=
  ⟨fun k => by simp [sample,normal_neg], ‖a‖, sample_bound a⟩

theorem sample_at (a : Symb) {k : Freq} (hk : k ≠ 0) :
    sample a k = a (normal k) := by simp [sample,hk]

def act (a : Symb) (f : H 2) : H 2 := mult (sample a) f

theorem act_mode (a : Symb) (f : H 2) (k : Freq) (b : Bool) :
    ⟪act a f, mode k b⟫_ℝ = sample a k * ⟪f, mode k b⟫_ℝ :=
  mult_mode (sample_weight a) f k b

theorem act_add (a b : Symb) (f : H 2) : act (a+b) f = act a f + act b f := by
  have he : sample (a+b) = fun k => sample a k + sample b k := by
    funext k
    by_cases hk : k = 0 <;> simp [sample,hk]
  rw [act,he]
  exact mult_add (sample_weight _) (sample_weight _) _

theorem act_smul (c : ℝ) (a : Symb) (f : H 2) : act (c • a) f = c • act a f := by
  have he : sample (c • a) = fun k => c * sample a k := by
    funext k
    by_cases hk : k = 0 <;> simp [sample,hk]
  rw [act,he]
  exact mult_smul (sample_weight _) _ _

theorem act_sq (a : Symb) (f : H 2) : ‖act a f‖^2 = ⟪f, act (a*a) f⟫_ℝ := by
  apply (mult_norm_hasSum (sample_weight a) f).unique
  refine (inner_mult_hasSum (sample_weight (a*a)) f).congr_fun ?_
  intro k
  by_cases hk : k = 0 <;> simp [sample,hk,pow_two]

theorem act_mono {a b : Symb} (h : ∀ n, a n ≤ b n) (f : H 2) :
    ⟪f, act a f⟫_ℝ ≤ ⟪f, act b f⟫_ℝ := by
  refine hasSum_le ?_ (inner_mult_hasSum (sample_weight a) f)
    (inner_mult_hasSum (sample_weight b) f)
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hk : k = 0
  · simp [sample,hk]
  · rw [sample_at _ hk, sample_at _ hk]
    exact h _

theorem act_one_le (f : H 2) : ⟪f, act 1 f⟫_ℝ ≤ ‖f‖^2 := by
  refine hasSum_le ?_ (inner_mult_hasSum (sample_weight 1) f) (parseval f)
  intro k
  apply mul_le_of_le_one_left (sq_nonneg _)
  by_cases hk : k = 0 <;> simp [sample,hk]

/-- Pairing in the scalar background conductivity. -/
abbrev Col := Fin 2 → H 2

def work (s : ℝ) (h g : Col) : ℝ :=
  ⟪h 0 + s • h 1, g 0⟫_ℝ + ⟪h 1 + s • h 0, g 1⟫_ℝ

def applied (v : V) (g : Col) : H 2 := v 0 • g 0 + v 1 • g 1

def coeff (s : ℝ) (v : V) (i : Fin 2) : Symb :=
  coord i * lin v * Ring.inverse (den s)

def correct (s : ℝ) (v : V) (f : H 2) : Col := fun i => act (coeff s v i) f

theorem coeff_apply {s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (v : V) (n : Dir) (i : Fin 2) :
    coeff s v i n = n.val i * (v 0 * n.val 0 + v 1 * n.val 1) * (1+s*Q n)⁻¹ := by
  rw [coeff, ContinuousMap.mul_apply, inverse_apply _ (den_pos (by linarith) (by linarith))]
  rfl

theorem correct_applied (s : ℝ) (v : V) (f : H 2) :
    applied v (correct s v f) = act (signal s v) f := by
  have he : signal s v = v 0 • coeff s v 0 + v 1 • coeff s v 1 := by
    ext n
    simp only [signal, Hsym, coeff, lin, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, smul_eq_mul]
    ring
  rw [he,act_add,act_smul,act_smul]
  rfl

theorem correct_mem {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (v : V) (f : H 2) :
    correct s v f ∈ G 2 := by
  apply mode_gradient
  · intro i b
    rw [correct, act_mode, sample]
    simp
  · intro k b
    by_cases hk : k = 0
    · simp [hk]
    obtain ⟨r,hr⟩ := freq_factor k
    simp only [correct, act_mode, sample_at _ hk, coeff_apply hs hs', hr]
    ring

theorem correct_work {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (v : V) (f : H 2)
    {g : Col} (hg : g ∈ G 2) :
    work s (correct s v f) g = ⟪f, applied v g⟫_ℝ := by
  let h := correct s v f
  let j : Col := fun i => (h i + s • (if i = 0 then h 1 else h 0)) - v i • f
  have hc (k : Freq) (b : Bool) :
      (k 0 : ℝ)*⟪j 0,mode k b⟫_ℝ + (k 1 : ℝ)*⟪j 1,mode k b⟫_ℝ = 0 := by
    by_cases hk : k = 0
    · simp [hk]
    obtain ⟨r,hr⟩ := freq_factor k
    let n := normal k
    have hden : 0 < 1 + s*Q n := den_pos (by linarith) (by linarith) n
    have ee : n.val 0 ^2 + n.val 1 ^2 + 2*s*n.val 0*n.val 1 = 1 + s*Q n := by
      rw [unit_eq,Q_apply]
      ring
    simp only [j, h, show (1:Fin 2) ≠ 0 by decide, ite_true, ite_false, correct, inner_sub_left,
      inner_add_left, real_inner_smul_left, act_mode, sample_at _ hk, coeff_apply hs hs', hr]
    rw [← show n = normal k from rfl]
    field_simp
    linear_combination (r * (v 0*n.val 0 + v 1*n.val 1) * ⟪f,mode k b⟫_ℝ) * ee
  have hz := mode_solenoidal hc g hg
  simp only [j, show (1:Fin 2) ≠ 0 by decide, ite_true, ite_false, inner_sub_left, real_inner_smul_left] at hz
  rw [applied, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change ⟪h 0 + s • h 1, g 0⟫_ℝ + ⟪h 1 + s • h 0, g 1⟫_ℝ = _
  linarith only [hz]

end Milton.P5
