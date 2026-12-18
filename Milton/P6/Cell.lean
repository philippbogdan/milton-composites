import Milton.P6.Hilbert
import Milton.P6.Waves
import Milton.P6.Phase

/-!
Uniform control of exact and trial fields on the normalized cell.
The phase set may vary with the approximation index. The constants
are independent of that set and the applied field.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Filter
open scoped Topology Classical InnerProductSpace

theorem load_add (e f : Fin 3 → ℂ) : load (e + f) = load e + load f := by
  apply PiLp.ext
  intro i
  exact map_add (Lp.constL 2 (volume : Measure T) ℂ) (e i) (f i)

theorem load_smul (a : ℂ) (e : Fin 3 → ℂ) : load (a • e) = a • load e := by
  apply PiLp.ext
  intro i
  exact map_smul (Lp.constL 2 (volume : Measure T) ℂ) a (e i)

theorem Solves.add {s : Set T} {z : ℂ} {e f : Fin 3 → ℂ} {E J E' J' : W}
    (h : Solves s z e E J) (h' : Solves s z f E' J') :
    Solves s z (e + f) (E + E') (J + J') := by
  refine ⟨?_, Gᗮ.add_mem h.2.1 h'.2.1, ?_⟩
  · rw [load_add, add_sub_add_comm]
    exact G.add_mem h.1 h'.1
  intro i
  simp only [PiLp.add_apply]
  filter_upwards [Lp.coeFn_add (J i) (J' i), Lp.coeFn_add (E i) (E' i),
    h.2.2 i, h'.2.2 i] with x hj he hl hl'
  simp only [hj, he, Pi.add_apply, hl, hl', mul_add]

theorem Solves.smul {s : Set T} {z : ℂ} {e : Fin 3 → ℂ} {E J : W}
    (h : Solves s z e E J) (a : ℂ) :
    Solves s z (a • e) (a • E) (a • J) := by
  refine ⟨?_, Gᗮ.smul_mem a h.2.1, ?_⟩
  · rw [load_smul, ← smul_sub]
    exact G.smul_mem a h.1
  intro i
  simp only [PiLp.smul_apply]
  filter_upwards [Lp.coeFn_smul a (J i), Lp.coeFn_smul a (E i),
    h.2.2 i] with x hj he hl
  simp only [hj, he, Pi.smul_apply, hl, smul_eq_mul]
  ring

theorem mean_change_le (X Y : W) (i : Fin 3) :
    ‖mean X i - mean Y i‖ ≤ ‖X - Y‖ := by
  rw [mean_inner, mean_inner, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map, mode_norm, one_mul]


theorem fieldLaw_apply (z : ℂ) (s : Set T) [Fact (MeasurableSet s)] (E : W) (i : Fin 3) :
    ∀ᵐ x : T, fieldLaw z (phase s) E i x = (if x ∈ s then z else 1) * E i x := by
  unfold fieldLaw
  simp only [PiLp.add_apply, PiLp.smul_apply]
  filter_upwards [Lp.coeFn_add (E i) ((z - 1) • ((phase s).starProjection E i)),
    Lp.coeFn_smul (z - 1) ((phase s).starProjection E i), phase_apply s E i]
    with x ha hm hp
  rw [ha, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul, hp]
  split <;> ring

theorem fieldLaw_eq {z : ℂ} {s : Set T} [Fact (MeasurableSet s)] {E J : W}
    (h : ∀ i, ∀ᵐ x : T, J i x = (if x ∈ s then z else 1) * E i x) :
    J = fieldLaw z (phase s) E := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [h i, fieldLaw_apply z s E i] with x hx hx'
  exact hx.trans hx'.symm

theorem solves_exists (s : Set T) (hs : MeasurableSet s) (z : ℂ) (hz : slit z)
    (e : Fin 3 → ℂ) : ∃ E J, Solves s z e E J := by
  let : Fact (MeasurableSet s) := ⟨hs⟩
  obtain ⟨_, _, h⟩ := hilbert (H := W) z hz
  obtain ⟨E, hE, hJ, _⟩ := h G (phase s) (load e)
  exact ⟨E, fieldLaw z (phase s) E, hE, hJ, fieldLaw_apply z s E⟩

theorem solves_unique {s : Set T} (hs : MeasurableSet s) {z : ℂ} (hz : slit z)
    {e : Fin 3 → ℂ} {E J E' J' : W} (h : Solves s z e E J) (h' : Solves s z e E' J') :
    E = E' ∧ J = J' := by
  let : Fact (MeasurableSet s) := ⟨hs⟩
  obtain ⟨_, _, hsol⟩ := hilbert (H := W) z hz
  obtain ⟨E₀, _, _, hu, _⟩ := hsol G (phase s) (load e)
  have hj := fieldLaw_eq h.2.2
  have hj' := fieldLaw_eq h'.2.2
  have hE := (hu E h.1 (hj ▸ h.2.1)).trans (hu E' h'.1 (hj' ▸ h'.2.1)).symm
  exact ⟨hE, by rw [hj, hj', hE]⟩

/-- For admissible test fields just the constitutive discrepancy is needed. -/
theorem residual (z : ℂ) (hz : slit z) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Set T) [Fact (MeasurableSet s)] (e : Fin 3 → ℂ)
      (E J : W), E - load e ∈ G → J ∈ Gᗮ → ∀ E' J', Solves s z e E' J' →
      ‖E' - E‖ + ‖J' - J‖ ≤ c * ‖fieldLaw z (phase s) E - J‖ := by
  obtain ⟨c, hc, hsol⟩ := hilbert (H := W) z hz
  refine ⟨c + 1, by positivity, ?_⟩
  intro s _ e E J hE hJ E' J' h'
  obtain ⟨E₀, _, _, hu, hb⟩ := hsol G (phase s) (load e)
  have hj := fieldLaw_eq h'.2.2
  have he := hu E' h'.1 (hj ▸ h'.2.1)
  rw [hj, he]
  specialize hb E
  rw [Submodule.starProjection_eq_self_iff.mpr hE, sub_self, norm_zero, zero_add] at hb
  have hp := G.norm_starProjection_apply_le (fieldLaw z (phase s) E - J)
  rw [map_sub, G.starProjection_apply_eq_zero_iff.mpr hJ, sub_zero] at hp
  have he' := hb.trans (mul_le_mul_of_nonneg_left hp hc.le)
  have hj' := dist_triangle (fieldLaw z (phase s) E₀) (fieldLaw z (phase s) E) J
  simp only [dist_eq_norm] at hj'
  linarith only [he', hj']

/-- If the pointwise law holds exactly, the two projection defects control
the distance to a genuine solution, uniformly over the geometry. -/
theorem stability (z : ℂ) (hz : slit z) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Set T), MeasurableSet s → ∀ (e : Fin 3 → ℂ),
      ∃ E J : W, Solves s z e E J ∧ ∀ X Y : W,
        (∀ i, ∀ᵐ x : T, Y i x = (if x ∈ s then z else 1) * X i x) →
        ‖E - X‖ + ‖J - Y‖ ≤
          c * (‖Gᗮ.starProjection (X - load e)‖ + ‖G.starProjection Y‖) := by
  obtain ⟨c, hc, hsol⟩ := hilbert (H := W) z hz
  refine ⟨c, hc, ?_⟩
  intro s hs e
  let : Fact (MeasurableSet s) := ⟨hs⟩
  obtain ⟨E, he, hj, _, hb⟩ := hsol G (phase s) (load e)
  refine ⟨E, fieldLaw z (phase s) E, ⟨he, hj, fieldLaw_apply z s E⟩, ?_⟩
  intro X Y hl
  rw [fieldLaw_eq hl, Submodule.starProjection_orthogonal_val]
  exact hb X

/-- Replace trials by true fields, keeping the same sets, loads and
limiting current. This statement makes no choice of geometry. -/
theorem correct (s : ℕ → Set T) (hs : ∀ n, MeasurableSet (s n))
    (z : ℂ) (hz : slit z) (e j : Fin 3 → ℂ) (X Y : ℕ → W)
    (law : ∀ n i, ∀ᵐ x : T, Y n i x = (if x ∈ s n then z else 1) * X n i x)
    (grad : Tendsto (fun n => Gᗮ.starProjection (X n - load e)) atTop (𝓝 0))
    (div : Tendsto (fun n => G.starProjection (Y n - load j)) atTop (𝓝 0))
    (avg : ∀ n i, mean (Y n) i = j i) :
    ∃ E J : ℕ → W, (∀ n, Solves (s n) z e (E n) (J n)) ∧
      ∀ i, Tendsto (fun n => mean (J n) i) atTop (𝓝 (j i)) := by
  obtain ⟨c, _, hsol⟩ := stability z hz
  choose E J h hbound using fun n => hsol (s n) (hs n) e
  refine ⟨E, J, h, ?_⟩
  have hd : Tendsto (fun n => G.starProjection (Y n)) atTop (𝓝 0) := by
    simpa only [map_sub, G.starProjection_apply_eq_zero_iff.mpr (load_mem j),
      sub_zero] using div
  have ht : Tendsto (fun n => c *
      (‖Gᗮ.starProjection (X n - load e)‖ + ‖G.starProjection (Y n)‖)) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero, mul_zero] using (grad.norm.add hd.norm).const_mul c
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← avg n i]
  exact (mean_change_le (J n) (Y n) i).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hbound n (X n) (Y n) (law n)))

end Milton.P6
