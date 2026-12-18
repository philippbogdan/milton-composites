import Milton.Defs.P6
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
All diagonal entries stay in a common open half-plane. Arithmetic means
preserve that half-plane and reciprocation changes the sign of its slope.
This controls every denominator, including in the two rotated joins.
-/
noncomputable section
namespace Milton.P6

open Tree

/-- The linear form is the real part after multiplication by `1 - t I`. -/
def Tilt (t : ℝ) (a : ℂ) : Prop := 0 < a.re + t * a.im

theorem exists_tilt (z : ℂ) (hz : slit z) : ∃ t : ℝ, Tilt t z := by
  rcases hz with h | h
  · exact ⟨0, by simpa [Tilt] using h⟩
  · refine ⟨(1 - z.re) / z.im, ?_⟩
    rw [Tilt, div_mul_cancel₀ _ h, add_sub_cancel]
    norm_num

namespace Tilt
variable {t θ : ℝ} {a b : ℂ}

theorem one (t : ℝ) : Tilt t 1 := by simp [Tilt]

theorem ne_zero (ha : Tilt t a) : a ≠ 0 := by
  rintro rfl
  simp [Tilt] at ha

theorem inv (ha : Tilt t a) : Tilt (-t) a⁻¹ := by
  have h : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha.ne_zero
  unfold Tilt at *
  rw [Complex.inv_re, Complex.inv_im]
  convert div_pos ha h using 1
  ring

theorem mean (ha : Tilt t a) (hb : Tilt t b) (hθ : 0 < θ) (hθ' : θ < 1) :
    Tilt t (arith θ a b) := by
  unfold Tilt at *
  convert add_pos (mul_pos hθ ha) (mul_pos (sub_pos.mpr hθ') hb) using 1
  simp [arith, Complex.mul_re, Complex.mul_im]
  ring

theorem denom_ne (ha : Tilt t a) (hb : Tilt t b) (hθ : 0 < θ) (hθ' : θ < 1) :
    denom θ a b ≠ 0 :=
  (hb.mean ha hθ hθ').ne_zero

theorem harmonic (ha : Tilt t a) (hb : Tilt t b) (hθ : 0 < θ) (hθ' : θ < 1) :
    Tilt t (harm θ a b) := by
  have hr : harm θ a b = (arith θ a⁻¹ b⁻¹)⁻¹ := by
    rw [harm, ← inv_div]
    congr 1
    unfold arith denom
    have ha0 := ha.ne_zero
    have hb0 := hb.ne_zero
    field_simp
  rw [hr]
  simpa only [neg_neg] using (ha.inv.mean hb.inv hθ hθ').inv

end Tilt

theorem eval_tilt (U : Tree) (hU : valid U) {z : ℂ} {t : ℝ} (hz : Tilt t z) :
    Safe U z ∧ ∀ k, Tilt t (eval U z k) := by
  induction U with
  | P => exact ⟨trivial, fun _ => hz⟩
  | Q => exact ⟨trivial, fun _ => Tilt.one t⟩
  | turn i j U ih =>
    obtain ⟨hs, h⟩ := ih hU
    exact ⟨hs, fun k => h (Equiv.swap i j k)⟩
  | layer i θ U V ihu ihv =>
    obtain ⟨hθ, hθ', hU, hV⟩ := hU
    obtain ⟨su, hu⟩ := ihu hU
    obtain ⟨sv, hv⟩ := ihv hV
    refine ⟨⟨su, sv, (hu i).denom_ne (hv i) hθ hθ'⟩, ?_⟩
    intro k
    rw [eval]
    split
    · exact (hu k).harmonic (hv k) hθ hθ'
    · exact (hu k).mean (hv k) hθ hθ'

theorem safe (U : Tree) (hU : valid U) (z : ℂ) (hz : slit z) : Safe U z := by
  obtain ⟨_, ht⟩ := exists_tilt z hz
  exact (eval_tilt U hU ht).1

theorem eval_ne_zero (U : Tree) (hU : valid U) (z : ℂ) (hz : slit z) (i : Fin 3) :
    eval U z i ≠ 0 := by
  obtain ⟨_, ht⟩ := exists_tilt z hz
  exact ((eval_tilt U hU ht).2 i).ne_zero

end Milton.P6
