import Milton.P3.Solution

/-! Joint continuity in the complex contrast and load, locally uniform over
all measurable cells. All constants below are independent of the geometry. -/

noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6 InnerProductSpace

theorem open_omega : IsOpen Ω := Complex.isOpen_slitPlane

theorem continuous_load : Continuous load :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => H)).comp
    (continuous_pi fun i => (Lp.constL 2 (volume : Measure T) ℂ).continuous.comp
      (continuous_apply i))

theorem law_diff (A : Set T) [Fact (MeasurableSet A)] (z w : ℂ) (E : W) :
    fieldLaw z (phase A) E - fieldLaw w (phase A) E =
      (z - w) • (phase A).starProjection E := by
  unfold fieldLaw
  rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]

/-- A two-point estimate anchored at z. Only the electric field on the
right side is taken at the varying contrast w. -/
theorem compare_sol {z : ℂ} (hz : z ∈ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Set T), MeasurableSet A →
      ∀ {e e' : Vec} {E J E' J' : W} {w : ℂ},
        Solves A z e E J → Solves A w e' E' J' →
        ‖E - E'‖ + ‖J - J'‖ ≤
          C * (‖load e - load e'‖ + ‖z - w‖ * ‖E'‖) := by
  obtain ⟨c,hc,hc'⟩ := stability z hz
  refine ⟨c + 1, by positivity, ?_⟩
  intro A ha e e' E J E' J' w h h'
  let : Fact (MeasurableSet A) := ⟨ha⟩
  let Y := fieldLaw z (phase A) E'
  have hY : ‖Y - J'‖ ≤ ‖z - w‖ * ‖E'‖ := by
    unfold Y
    rw [fieldLaw_eq h'.2.2, law_diff, norm_smul]
    exact mul_le_mul_of_nonneg_left ((phase A).norm_starProjection_apply_le _) (norm_nonneg _)
  obtain ⟨X₀,Y₀,h₀,hb⟩ := hc' A ha e
  obtain ⟨rfl,rfl⟩ := solves_unique ha hz h h₀
  have hX : ‖Gᗮ.starProjection (E' - load e)‖ ≤ ‖load e - load e'‖ := by
    have hm : E' - load e' ∈ Gᗮᗮ := by rw [Submodule.orthogonal_orthogonal]; exact h'.1
    have hproj := Gᗮ.norm_starProjection_apply_le ((E' - load e) - (E' - load e'))
    rw [map_sub, Gᗮ.starProjection_apply_eq_zero_iff.mpr hm, sub_zero,
      sub_sub_sub_cancel_left, norm_sub_rev] at hproj
    exact hproj
  have hJ : ‖G.starProjection Y‖ ≤ ‖z - w‖ * ‖E'‖ := by
    have hproj := G.norm_starProjection_apply_le (Y - J')
    rw [map_sub, G.starProjection_apply_eq_zero_iff.mpr h'.2.1, sub_zero] at hproj
    exact hproj.trans hY
  have he := (hb E' Y (fieldLaw_apply z A E')).trans
    (mul_le_mul_of_nonneg_left (add_le_add hX hJ) hc.le)
  linarith only [he, hY, norm_nonneg (load e - load e'), norm_sub_le_norm_sub_add_norm_sub J Y J']

theorem sol_zero (A : Set T) (z : ℂ) : Solves A z 0 0 0 := by
  have he : load 0 = 0 := by
    apply PiLp.ext
    exact fun i => map_zero (Lp.constL 2 (volume : Measure T) ℂ)
  refine ⟨by rw [he, sub_zero]; exact G.zero_mem, Gᗮ.zero_mem, ?_⟩
  intro i
  change ∀ᵐ x : T, (0 : H) x = _ * (0 : H) x
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure T)] with x hx
  simp only [hx, Pi.zero_apply, mul_zero]

private theorem absorb {C d a b y M : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hsmall : C * b ≤ 1 / 2) (hd : 0 ≤ d) (hy : y ≤ M + d)
    (h : d ≤ C * (a + b * y)) : d ≤ 2 * C * (a + b * M) := by
  have h₁ := mul_le_mul_of_nonneg_left hy (mul_nonneg hC hb)
  have h₂ := mul_le_mul_of_nonneg_right hsmall hd
  linarith only [h, h₁, h₂]

/-- A common neighbourhood for every exact solution at this reading. -/
theorem nearby {r : Reading} (hr : r.1 ∈ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 r, ∀ A : Set T, MeasurableSet A →
      ∀ {E J X Y : W}, Solves A r.1 r.2 E J → Solves A u.1 u.2 X Y →
        ‖E - X‖ + ‖J - Y‖ < ε := by
  obtain ⟨C,hC,hb⟩ := compare_sol hr
  let M := C * ‖load r.2 - load 0‖
  let f (u : Reading) := 2 * C * (‖load r.2 - load u.2‖ + ‖r.1 - u.1‖ * M)
  have hc : Continuous f := continuous_const.mul
    ((continuous_const.sub (continuous_load.comp continuous_snd)).norm.add
      ((continuous_const.sub continuous_fst).norm.mul continuous_const))
  have h₁ : ∀ᶠ u in 𝓝 r, f u < ε :=
    (hc.tendsto r).eventually_lt_const (by simpa [f] using hε)
  have h₂ : ∀ᶠ u in 𝓝 r, C * ‖r.1 - u.1‖ < 1 / 2 :=
    ((show Continuous (fun u : Reading => C * ‖r.1 - u.1‖) by fun_prop).tendsto r).eventually_lt_const
      (by simp)
  filter_upwards [h₁,h₂] with u hu hsmall
  intro A ha E J X Y h h'
  have he : ‖E‖ ≤ M := by
    have he' := hb A ha h (sol_zero A r.1)
    simp only [sub_zero, sub_self, norm_zero, zero_mul, add_zero] at he'
    exact (le_add_of_nonneg_right (norm_nonneg J)).trans he'
  have hX : ‖X‖ ≤ M + (‖E - X‖ + ‖J - Y‖) := by
    have hsum := norm_add_le E (X - E)
    rw [add_sub_cancel, norm_sub_rev X E] at hsum
    exact hsum.trans (add_le_add he (le_add_of_nonneg_right (norm_nonneg _)))
  exact (absorb hC.le (norm_nonneg _) hsmall.le (by positivity) hX (hb A ha h h')).trans_lt hu

end Milton.P3
