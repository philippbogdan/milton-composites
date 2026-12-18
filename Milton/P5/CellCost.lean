import Milton.P5.CellMoments
import Milton.P1.Fields

/-! The scalar variational problem written in the torus Hilbert space.
The two phase contributions are evaluated using the same gradient and
the same fixed phase mask. -/

noncomputable section
namespace Milton.P5

open MeasureTheory Milton.Transport
open scoped Milton.Transport InnerProductSpace Classical

theorem work_self (s : ℝ) (g : Col) :
    work s g g = ⟪g 0, g 0⟫_ℝ + ⟪g 1, g 1⟫_ℝ + 2*s*⟪g 0,g 1⟫_ℝ := by
  simp only [work, inner_add_left, real_inner_smul_left, real_inner_comm (g 0) (g 1)]
  ring

theorem work_sub (s t : ℝ) (g h : Col) :
    work s (g-t • h) (g-t • h) = work s g g - 2*t*work s h g + t^2*work s h h := by
  simp only [work, Pi.sub_apply, Pi.smul_apply, inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (h 0) (g 0),
    real_inner_comm (h 0) (g 1), real_inner_comm (h 1) (g 0), real_inner_comm (h 1) (g 1)]
  ring

theorem applied_sub (v : V) (g h : Col) (t : ℝ) :
    applied v (g-t • h) = applied v g - t • applied v h := by
  simp only [applied,Pi.sub_apply,Pi.smul_apply,smul_sub,smul_add,
    smul_comm (v 0) t, smul_comm (v 1) t]
  abel

theorem applied_bound {s : ℝ} {v : V} (hs : 0 < s) (hs' : s < 1/2)
    (hv : v 0 ^2 + v 1^2 ≤ 2) (g : Col) : ‖applied v g‖^2 ≤ 4*work s g g := by
  have hs0 := sq_nonneg ‖g 0 + g 1‖
  have hv0 := sq_nonneg ‖v 0 • g 1 - v 1 • g 0‖
  have hsum : 0 ≤ ⟪g 0,g 0⟫_ℝ + ⟪g 1,g 1⟫_ℝ :=
    add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  simp only [← real_inner_self_eq_norm_sq, applied, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (g 0) (g 1), work_self] at hs0 hv0 ⊢
  linarith only [hv0, mul_le_mul_of_nonneg_right hv hsum, mul_nonneg hs.le hs0,
    mul_nonneg (sub_nonneg.mpr hs'.le) hsum]

private def heat (s : ℝ) (f : Col) (x : T 2) :=
  f 0 x * f 0 x + f 1 x * f 1 x + (2*s)*(f 0 x * f 1 x)

private theorem int_mul (f g : H 2) : Integrable (fun x : T 2 => f x * g x) :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private theorem int_heat (s : ℝ) (f : Col) : Integrable (heat s f) :=
  ((int_mul (f 0) (f 0)).add (int_mul (f 1) (f 1))).add
    ((int_mul (f 0) (f 1)).const_mul (2*s))

private theorem heat_work (s : ℝ) (f : Col) :
    (∫ x : T 2, heat s f x) = work s f f := by
  have hi : Integrable (fun x : T 2 => f 0 x * f 0 x + f 1 x * f 1 x) :=
    (int_mul (f 0) (f 0)).add (int_mul (f 1) (f 1))
  rw [work_self]
  unfold heat
  rw [integral_add hi ((int_mul _ _).const_mul _),integral_const_mul,
    integral_add (int_mul _ _) (int_mul _ _)]
  simp only [L2.inner_def, Real.inner_apply]

private def total (e : V) (g : Col) : Col :=
  fun i => e i • Milton.P1.unitField + g i

private theorem total_ae (e : V) (g : Col) (i : Fin 2) :
    ∀ᵐ x : T 2, total e g i x = e i + g i x := by
  unfold total
  filter_upwards [Lp.coeFn_add (e i • Milton.P1.unitField) (g i),
    Lp.coeFn_smul (e i) Milton.P1.unitField, Lp.coeFn_const 2
      (volume : Measure (T 2)) (1:ℝ)] with x ha hb hc
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,Milton.P1.unitField,hc]
  simp

private theorem total_work (s : ℝ) (e : V) {g : Col} (hg : g ∈ G 2) :
    work s (total e g) (total e g) = shear s e + work s g g := by
  have ho : ⟪Milton.P1.unitField, Milton.P1.unitField⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hu : (∫ _x : T 2, (1:ℝ)) = 1 := by simp
    refine Eq.trans ?_ hu
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) (1:ℝ)] with x h
    simp only [Real.inner_apply, Milton.P1.unitField,h, Function.const_apply, one_mul]
  have hi (i) : ⟪g i, Milton.P1.unitField⟫_ℝ = 0 := by
    rw [real_inner_comm,Milton.P1.gradient_zero hg]
  simp only [work_self, total, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hi, Milton.P1.gradient_zero hg, ho, shear]
  ring

theorem applied_ae (v : V) (g : Col) :
    ∀ᵐ x : T 2, applied v g x = v 0 * g 0 x + v 1 * g 1 x := by
  filter_upwards [Lp.coeFn_add (v 0 • g 0) (v 1 • g 1), Lp.coeFn_smul (v 0) (g 0),
    Lp.coeFn_smul (v 1) (g 1)] with x h h₀ h₁
  simp only [applied,h,Pi.add_apply,h₀,h₁,Pi.smul_apply,smul_eq_mul]

variable {S : Set (T 2)} (hS : MeasurableSet S)

theorem cell_cost {s t : ℝ} {v e : V} (he : v 0 * e 0 + v 1 * e 1 = 1)
    {g : Col} (hg : g ∈ G 2) :
    energy S (probe s t v) (fun _ => e) (fun _ => g) =
      shear s e + work s g g + t*‖mark hS + mask hS (applied v g)‖^2 := by
  let Z := mark hS + mask hS (applied v g)
  rw [← total_work s e hg, ← heat_work, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply]
  rw [← integral_const_mul, ← integral_add (int_heat _ _) ((int_mul Z Z).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [total_ae e g 0,total_ae e g 1,applied_ae v g,
    Lp.coeFn_add (mark hS) (mask hS (applied v g)), mark_ae hS, mask_ae hS (applied v g)]
    with x h₀ h₁ ha hz hm hc
  have h₃ : v 0 * (e 0 + g 0 x) + v 1 * (e 1 + g 1 x) =
      1 + (v 0 * g 0 x + v 1 * g 1 x) := by linarith only [he]
  by_cases h : x ∈ S <;>
    simp only [Z, probe, shear, heat,h₀,h₁,h₃,hz,Pi.add_apply,hm,hc,ha,h,ite_true,ite_false,
      Bool.false_eq_true] <;> ring

end Milton.P5
