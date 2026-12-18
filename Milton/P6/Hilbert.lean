import Milton.P6.Safety
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
The character of the two phases enters through the two scalars 1 and z.
Multiplication by the indicator of the first phase projects onto A. With G
the gradient subspace and P its orthogonal projection, the update
`e + P (x - e - a • fieldLaw z A x)` is a contraction for suitable a.
Its fixed point gives the exact electric field and a uniform residual
bound. The same constants work for all projections and applied fields.
-/
noncomputable section
namespace Milton.P6
open scoped InnerProductSpace NNReal

private theorem scale_bound {u : ℂ} (hu : 0 < u.re) {r : ℝ} (hr : 0 < r)
    (h : r ≤ u.re / Complex.normSq u) : ‖1 - (r : ℂ) * u‖ < 1 := by
  have hsq : 0 < Complex.normSq u := Complex.normSq_pos.mpr <| by
    intro hz
    simp [hz] at hu
  have hru := (le_div_iff₀ hsq).mp h
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm,
    Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left hru hr.le, mul_pos hr hu]

/-- Multiply both phases into the open disk of radius one centred at one. -/
theorem slit_scale (z : ℂ) (hz : slit z) :
    ∃ a : ℂ, a ≠ 0 ∧ ‖1 - a‖ < 1 ∧ ‖1 - a*z‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_tilt z hz
  let u : ℂ := ⟨1, -t⟩
  have hu : 0 < u.re := zero_lt_one
  have hv : 0 < (u*z).re := by simpa [Tilt, Complex.mul_re, u] using ht
  have pos (v : ℂ) (h : 0 < v.re) : 0 < v.re / Complex.normSq v := by
    exact div_pos h (Complex.normSq_pos.mpr <| by intro h'; simp [h'] at h)
  let r := min (u.re / Complex.normSq u) ((u*z).re / Complex.normSq (u*z))
  have hr : 0 < r := lt_min (pos u hu) (pos (u*z) hv)
  have h1 := scale_bound hu hr (min_le_left _ _)
  have h2 := scale_bound hv hr (min_le_right _ _)
  refine ⟨r * u, ?_, h1, by rwa [mul_assoc]⟩
  intro h
  simp [h] at h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Act by z on A and by 1 on its orthogonal complement. -/
def fieldLaw (z : ℂ) (A : Submodule ℂ H) [A.HasOrthogonalProjection] (x : H) : H :=
  x + (z - 1) • A.starProjection x

theorem fieldLaw_sub (z : ℂ) (A : Submodule ℂ H) [A.HasOrthogonalProjection] (x y : H) :
    fieldLaw z A (x - y) = fieldLaw z A x - fieldLaw z A y := by
  unfold fieldLaw
  rw [map_sub, smul_sub]
  abel

theorem fieldLaw_norm (z : ℂ) (A : Submodule ℂ H) [A.HasOrthogonalProjection] (x : H) :
    ‖fieldLaw z A x‖ ≤ (1 + ‖z - 1‖) * ‖x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (A.norm_starProjection_apply_le x) (norm_nonneg _))

private theorem proj_pythagoras (A : Submodule ℂ H) {x y : H} (hx : x ∈ A)
    (hy : y ∈ Aᗮ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y
    ((A.mem_orthogonal _).mp hy _ hx)

theorem fieldLaw_contraction (z a : ℂ) {q : ℝ} (h1 : ‖1 - a‖ ≤ q) (h2 : ‖1 - a*z‖ ≤ q)
    (A : Submodule ℂ H) [A.HasOrthogonalProjection] (x : H) :
    ‖x - a • fieldLaw z A x‖ ≤ q * ‖x‖ := by
  have hq := (norm_nonneg _).trans h1
  have hx := A.starProjection_apply_mem x
  have hy : x - A.starProjection x ∈ Aᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hi := proj_pythagoras A hx hy
  rw [add_sub_cancel] at hi
  have hs := proj_pythagoras A (A.smul_mem (1-a*z) hx) (Aᗮ.smul_mem (1-a) hy)
  have hsplit : x - a • fieldLaw z A x =
      (1-a*z) • A.starProjection x + (1-a) • (x - A.starProjection x) := by
    unfold fieldLaw
    module
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _)), hsplit, hs, mul_pow, hi,
    mul_add, norm_smul, norm_smul, mul_pow, mul_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hq).mpr h2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hq).mpr h1) (sq_nonneg _))


private def update (z a : ℂ) (G A : Submodule ℂ H)
    [G.HasOrthogonalProjection] [A.HasOrthogonalProjection] (e x : H) : H :=
  e + G.starProjection (x - e - a • fieldLaw z A x)

private theorem update_contracts (z a : ℂ) {q : ℝ≥0} (hq : q < 1)
    (h1 : ‖1 - a‖ ≤ (q : ℝ)) (h2 : ‖1 - a*z‖ ≤ (q : ℝ))
    (G A : Submodule ℂ H) [G.HasOrthogonalProjection] [A.HasOrthogonalProjection]
    (e : H) : ContractingWith q (update z a G A e) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  unfold update
  rw [add_sub_add_left_eq_sub, ← map_sub]
  refine (G.norm_starProjection_apply_le _).trans ?_
  convert fieldLaw_contraction z a h1 h2 A (x - y) using 2
  rw [fieldLaw_sub, smul_sub]
  abel

private theorem update_fixed (z a : ℂ) (ha : a ≠ 0) (G A : Submodule ℂ H)
    [G.HasOrthogonalProjection] [A.HasOrthogonalProjection] (e x : H) :
    Function.IsFixedPt (update z a G A e) x ↔ x - e ∈ G ∧ fieldLaw z A x ∈ Gᗮ := by
  change e + G.starProjection (x - e - a • fieldLaw z A x) = x ↔ _
  rw [add_comm, ← eq_sub_iff_add_eq]
  constructor
  · intro h
    have hx : x - e ∈ G := h ▸ G.starProjection_apply_mem _
    rw [map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr hx, sub_eq_self,
      smul_eq_zero] at h
    exact ⟨hx, G.starProjection_apply_eq_zero_iff.mp (h.resolve_left ha)⟩
  · rintro ⟨hx, hL⟩
    rw [map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr hx,
      G.starProjection_apply_eq_zero_iff.mpr hL, smul_zero, sub_zero]

private theorem update_dist (z a : ℂ) (G A : Submodule ℂ H)
    [G.HasOrthogonalProjection] [A.HasOrthogonalProjection] (e x : H) :
    dist x (update z a G A e x) ≤ (1 + ‖a‖) *
      (‖(x - e) - G.starProjection (x - e)‖ + ‖G.starProjection (fieldLaw z A x)‖) := by
  have hd : x - update z a G A e x = (x - e) - G.starProjection (x - e) +
      a • G.starProjection (fieldLaw z A x) := by
    rw [update, map_sub, map_smul]
    abel
  rw [dist_eq_norm, hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  linarith only [mul_nonneg (norm_nonneg a) (norm_nonneg ((x-e) - G.starProjection (x-e))),
    norm_nonneg (G.starProjection (fieldLaw z A x))]

variable [CompleteSpace H]

/-- Uniform solvability and an a posteriori estimate. This version keeps
the constants explicit for use over sets of contrasts. -/
theorem hilbert_scale (z a : ℂ) (ha : a ≠ 0) (q : ℝ≥0) (hq : q < 1)
    (h1 : ‖1 - a‖ ≤ (q : ℝ)) (h2 : ‖1 - a*z‖ ≤ (q : ℝ))
    (G A : Submodule ℂ H) [G.HasOrthogonalProjection] [A.HasOrthogonalProjection]
    (e : H) :
    ∃ E : H, E - e ∈ G ∧ fieldLaw z A E ∈ Gᗮ ∧
      (∀ y : H, y - e ∈ G → fieldLaw z A y ∈ Gᗮ → y = E) ∧
      ∀ x : H, ‖E - x‖ + ‖fieldLaw z A E - fieldLaw z A x‖ ≤
        ((2 + ‖z - 1‖) * (1 + ‖a‖) / (1 - (q : ℝ))) *
        (‖(x - e) - G.starProjection (x - e)‖ + ‖G.starProjection (fieldLaw z A x)‖) := by
  have hc := update_contracts z a hq h1 h2 G A e
  let E := ContractingWith.fixedPoint _ hc
  obtain ⟨he, hJ⟩ := (update_fixed z a ha G A e E).mp hc.fixedPoint_isFixedPt
  refine ⟨E, he, hJ, ?_, ?_⟩
  · exact fun y hy hY => hc.fixedPoint_unique ((update_fixed z a ha G A e y).mpr ⟨hy, hY⟩)
  intro x
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hq)
  have hdist : ‖E - x‖ ≤ (1 + ‖a‖) *
      (‖(x - e) - G.starProjection (x - e)‖ + ‖G.starProjection (fieldLaw z A x)‖)
        / (1 - (q : ℝ)) := by
    rw [← dist_eq_norm, dist_comm]
    exact (hc.dist_fixedPoint_le x).trans (div_le_div_of_nonneg_right
      (update_dist z a G A e x) hp.le)
  have hL := fieldLaw_norm z A (E - x)
  rw [fieldLaw_sub] at hL
  calc
    _ ≤ (2 + ‖z - 1‖) * ‖E - x‖ := by linarith only [hL]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 + ‖z - 1‖ by positivity)).trans
      (le_of_eq (by ring))

/-- For a fixed contrast the estimate is independent of both subspaces. -/
theorem hilbert (z : ℂ) (hz : slit z) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G A : Submodule ℂ H)
      [G.HasOrthogonalProjection] [A.HasOrthogonalProjection] (e : H),
      ∃ E : H, E - e ∈ G ∧ fieldLaw z A E ∈ Gᗮ ∧
        (∀ y : H, y - e ∈ G → fieldLaw z A y ∈ Gᗮ → y = E) ∧
        ∀ x : H, ‖E - x‖ + ‖fieldLaw z A E - fieldLaw z A x‖ ≤
          c * (‖(x - e) - G.starProjection (x - e)‖ + ‖G.starProjection (fieldLaw z A x)‖) := by
  obtain ⟨a, ha, h1, h2⟩ := slit_scale z hz
  let q : ℝ≥0 := ⟨max ‖1-a‖ ‖1-a*z‖, (norm_nonneg _).trans (le_max_left _ _)⟩
  have hq : (q : ℝ) < 1 := max_lt h1 h2
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
  refine ⟨(2 + ‖z - 1‖) * (1 + ‖a‖) / (1 - (q : ℝ)), by positivity, ?_⟩
  intro G A _ _ e
  exact hilbert_scale z a ha q (NNReal.coe_lt_coe.mp hq)
    (le_max_left _ _) (le_max_right _ _) G A e

end Milton.P6
