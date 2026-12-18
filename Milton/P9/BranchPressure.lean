import Milton.P9.JointBands
import Milton.P9.Node
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Axial pressure for the child boxes

Place a translated copy of the incoming pressure at each of the two
transverse offsets, scaling its width by the radius. Giving each copy
half the mass preserves the zero first moment. Taking the product over
the section gives exactly the required stress on every child box.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {p : ℝ → ℝ} {B : ℝ}

theorem size (d : ℕ) : 0 < radius d ∧ radius d < 1/2 :=
  radius_bounds d

def offset (s : Bool) : ℝ := if s then 1/2 else -1/2

def scaled (d : ℕ) (p : ℝ → ℝ) (s : Bool) (x : ℝ) :=
  p ((x-offset s) / radius d)

def children (d : ℕ) (p : ℝ → ℝ) (x : ℝ) :=
  (2 * radius d)⁻¹ * (scaled d p false x + scaled d p true x)

theorem scaled_smooth (d : ℕ) (hs : ContDiff ℝ ∞ p) (s : Bool) :
    ContDiff ℝ ∞ (scaled d p s) :=
  hs.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem scaled_support (d : ℕ) (ht : tsupport p ⊆ Ioo (-1) 1) (s : Bool) :
    tsupport (scaled d p s) ⊆ Ioo (-1) 1 := by
  intro x hx
  have h : tsupport (scaled d p s) ⊆ (fun t => (t-offset s)/radius d) ⁻¹' tsupport p := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun _ hy => subset_tsupport p hy
  have he : (x-offset s)/radius d ∈ Ioo (-1) 1 := ht (h hx)
  have hr := size d
  have hl := (lt_div_iff₀ hr.1).mp he.1
  have hu := (div_lt_iff₀ hr.1).mp he.2
  cases s <;> norm_num [offset] at hl hu <;> constructor <;> linarith [hr.2]

theorem scaled_integrable (d : ℕ) (hp : Pressure B p) (s : Bool) :
    Integrable (scaled d p s) ∧ Integrable (fun x => x * scaled d p s x) := by
  have hc := (scaled_smooth d hp.smooth s).continuous
  have ht := compact_of_support (scaled_support d hp.support s)
  exact ⟨hc.integrable_of_hasCompactSupport ht,
    (continuous_id.mul hc).integrable_of_hasCompactSupport ht.mul_left⟩

theorem scaled_moment (d : ℕ) (hp : Pressure B p) (s : Bool) :
    (∫ x, scaled d p s x) = radius d ∧
    (∫ x, x * scaled d p s x) = radius d * offset s := by
  have hr := (size d).1
  have h (f : ℝ → ℝ) : (∫ x, f ((x-offset s)/radius d)) = radius d * ∫ t, f t := by
    rw [integral_sub_right_eq_self (fun x => f (x/radius d)) (offset s)]
    simp_rw [div_eq_mul_inv,mul_comm _ (radius d)⁻¹]
    rw [Measure.integral_comp_mul_left,inv_inv,abs_of_pos hr,smul_eq_mul]
  constructor
  · exact (h p).trans (by rw [hp.mass,mul_one])
  let f := fun t => radius d * (t * p t) + offset s * p t
  have he : (fun x => x * scaled d p s x) = fun x => f ((x-offset s)/radius d) := by
    funext x
    unfold scaled f
    field_simp
    ring
  rw [he,h f]
  unfold f
  rw [integral_add (hp.integrable.2.const_mul _) (hp.integrable.1.const_mul _),
    integral_const_mul,integral_const_mul,hp.first,hp.mass]
  ring

theorem children_pressure (d : ℕ) (hp : Pressure B p) :
    ∃ K : ℝ, 0 < K ∧ Pressure K (children d p) := by
  apply pressure_exists
  · exact contDiff_const.mul
      ((scaled_smooth d hp.smooth false).add (scaled_smooth d hp.smooth true))
  · have he : tsupport (children d p) ⊆
        tsupport (fun x => scaled d p false x + scaled d p true x) :=
      tsupport_mul_subset_right
    exact he.trans ((tsupport_add _ _).trans (union_subset
      (scaled_support d hp.support false) (scaled_support d hp.support true)))
  · unfold children
    rw [integral_const_mul, integral_add (scaled_integrable d hp false).1
      (scaled_integrable d hp true).1, (scaled_moment d hp false).1, (scaled_moment d hp true).1,
      ← two_mul,inv_mul_cancel₀]
    have := (size d).1
    positivity
  · have h (x : ℝ) : x * children d p x =
        (2 * radius d)⁻¹ * (x * scaled d p false x + x * scaled d p true x) := by
      unfold children
      ring
    simp_rw [h]
    rw [integral_const_mul, integral_add (scaled_integrable d hp false).2
      (scaled_integrable d hp true).2, (scaled_moment d hp false).2,(scaled_moment d hp true).2]
    rw [show offset false = -offset true by norm_num [offset],mul_neg,neg_add_cancel,mul_zero]

end Milton.P9.Branch.Cell
