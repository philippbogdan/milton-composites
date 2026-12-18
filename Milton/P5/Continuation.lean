import Milton.P5.Recovery
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

/-!
Only positive real conductivities are tested. First continue the
coefficients from 0 < s < 1/2 to −1 < s < 1. Their even parts are
analytic functions of u = s² on u < 1. At u = −L² the real part of
the axis selector becomes (1 + L² q²)⁻¹. This argument needs neither
complex conductivity tests nor extraction in a space of analytic laws.
-/

noncomputable section
namespace Milton.P5
open Set Filter
open scoped Topology

def evenPart (v : V) (u : ℝ) : Symb := Hsym v * alpha u

def evenDiag (D : Moments) (a : Symb) (u : ℝ) : ℝ :=
  K D a a + u*K D (Q*a) (Q*a)

private theorem analytic_signal (v : V) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    AnalyticAt ℝ (fun s => signal s v) s := by
  have hd : AnalyticAt ℝ den s := (analyticAt_const (v := (1:Symb))).fun_add
    (analyticAt_id.fun_smul (analyticAt_const (v := Q)))
  have hi : AnalyticAt ℝ Ring.inverse (den s) :=
    analyticOnNhd_inverse _ (inverse_unit _ (den_pos hs.1 hs.2))
  exact (analyticAt_const (v := Hsym v)).fun_mul (hi.fun_comp hd)

private theorem analytic_even (v : V) {u : ℝ} (hu : u ∈ Iio (1:ℝ)) :
    AnalyticAt ℝ (evenPart v) u := by
  have hd : AnalyticAt ℝ atten u := (analyticAt_const (v := (1:Symb))).fun_sub
    (analyticAt_id.fun_smul (analyticAt_const (v := Q*Q)))
  have hi : AnalyticAt ℝ Ring.inverse (atten u) :=
    analyticOnNhd_inverse _ (inverse_unit _ (atten_pos hu))
  exact (analyticAt_const (v := Hsym v)).fun_mul (hi.fun_comp hd)

private theorem analytic_mu {D : Moments} (h : Regular D)
    {f : ℝ → Symb} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun u => μ D (f u)) x :=
  (h.linear.analyticAt _).fun_comp hf

private theorem analytic_diag {D : Moments} (h : Regular D)
    {f : ℝ → Symb} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun u => K D (f u) (f u)) x :=
  (h.bilinear.analyticAt_bilinear _).comp₂ hf hf

private theorem analytic_evenDiag {D : Moments} (h : Regular D)
    {f : ℝ → Symb} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun u => evenDiag D (f u) u) x :=
  (analytic_diag h hf).fun_add
    (analyticAt_id.fun_mul (analytic_diag h ((analyticAt_const (v := Q)).fun_mul hf)))

private theorem extend_eq {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsPreconnected U)
    (h₀ : (1:ℝ)/4 ∈ U) (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (h : ∀ x, 0 < x → x < 1/2 → f x = g x) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hU h₀
  filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1:ℝ)/4 < 1/2)]
    with x hx
  exact h x hx.1 hx.2

private theorem continue_s {D E : Moments} {L : Law}
    (hD : Regular D) (hE : Regular E) (d : Fits D L) (e : Fits E L)
    {v z : V} (hv : v 0^2 + v 1^2 ≤ 2) (hz : v 0*z 0 + v 1*z 1 = 1)
    {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    μ D (signal s v) = μ E (signal s v) ∧
    K D (signal s v) (signal s v) = K E (signal s v) (signal s v) := by
  constructor
  · exact extend_eq isPreconnected_Ioo (by constructor <;> norm_num)
      (fun _ h => analytic_mu hD (analytic_signal v h))
      (fun _ h => analytic_mu hE (analytic_signal v h))
      (fun _ h h' => (d.identify e hv hz h h').2.1) hs
  · exact extend_eq isPreconnected_Ioo (by constructor <;> norm_num)
      (fun _ h => analytic_diag hD (analytic_signal v h))
      (fun _ h => analytic_diag hE (analytic_signal v h))
      (fun _ h h' => (d.identify e hv hz h h').2.2) hs

private theorem decompose (v : V) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    signal s v = evenPart v (s^2) + (-s) • (Q * evenPart v (s^2)) := by
  have hu : s^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  ext n
  have ha : 0 < 1 - s^2 * Q n ^2 := by rw [pow_two (Q n)]; exact atten_pos hu n
  have hd : 0 < 1 + s*Q n := den_pos hs.1 hs.2 n
  simp only [signal, evenPart, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, inverse_apply _ (den_pos hs.1 hs.2), alpha_apply hu]
  rw [show den s n = 1+s*Q n from rfl]
  field_simp
  ring

private theorem even_eq {D : Moments} (h : Regular D) (v : V) {s : ℝ}
    (hs : s ∈ Ioo (-1:ℝ) 1) :
    μ D (signal s v) + μ D (signal (-s) v) = 2 * μ D (evenPart v (s^2)) ∧
    K D (signal s v) (signal s v) + K D (signal (-s) v) (signal (-s) v) =
      2 * evenDiag D (evenPart v (s^2)) (s^2) := by
  have hn : -s ∈ Ioo (-1:ℝ) 1 := by
    constructor <;> linarith only [hs.1,hs.2]
  rw [decompose v hs, decompose v hn, neg_sq, neg_neg]
  simp only [evenDiag, h.add, h.smul, h.pair_add, h.pair_add_right,
    h.pair_smul, h.pair_smul_right]
  constructor <;> ring

private theorem on_positive {D E : Moments} {L : Law}
    (hD : Regular D) (hE : Regular E) (d : Fits D L) (e : Fits E L)
    {v z : V} (hv : v 0^2 + v 1^2 ≤ 2) (hz : v 0*z 0 + v 1*z 1 = 1)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    μ D (evenPart v u) = μ E (evenPart v u) ∧
    evenDiag D (evenPart v u) u = evenDiag E (evenPart v u) u := by
  have hs : Real.sqrt u ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · linarith only [Real.sqrt_nonneg u]
    · exact (Real.sqrt_lt hu.le zero_le_one).mpr (by linarith)
  have hn : -Real.sqrt u ∈ Ioo (-1:ℝ) 1 := by
    constructor <;> linarith only [hs.1,hs.2]
  have h₁ := even_eq hD v hs
  have h₂ := even_eq hE v hs
  rw [Real.sq_sqrt hu.le] at h₁ h₂
  have ep := continue_s hD hE d e hv hz hs
  have en := continue_s hD hE d e hv hz hn
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,ep.1,ep.2,en.1,en.2]

theorem continue_tests {D E : Moments} {L : Law}
    (hD : Regular D) (hE : Regular E) (d : Fits D L) (e : Fits E L)
    {v z : V} (hv : v 0^2 + v 1^2 ≤ 2) (hz : v 0*z 0 + v 1*z 1 = 1)
    {u : ℝ} (hu : u < 1) :
    μ D (evenPart v u) = μ E (evenPart v u) ∧
    evenDiag D (evenPart v u) u = evenDiag E (evenPart v u) u := by
  constructor
  · exact extend_eq isPreconnected_Iio (by norm_num)
      (fun _ h => analytic_mu hD (analytic_even v h))
      (fun _ h => analytic_mu hE (analytic_even v h))
      (fun _ h h' => (on_positive hD hE d e hv hz h h').1) hu
  · exact extend_eq isPreconnected_Iio (by norm_num)
      (fun _ h => analytic_evenDiag hD (analytic_even v h))
      (fun _ h => analytic_evenDiag hE (analytic_even v h))
      (fun _ h h' => (on_positive hD hE d e hv hz h h').2) hu

end Milton.P5
