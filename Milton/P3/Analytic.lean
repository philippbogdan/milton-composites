import Milton.P3.Perturbation
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
Holomorphy follows directly from the weak cell equations. The derivative
of the current at z solves the cell problem with a prescribed source
equal to the electric field restricted to the variable phase.
-/

noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6 InnerProductSpace

private theorem law_smul (A : Set T) [Fact (MeasurableSet A)]
    (z a : ℂ) (E : W) :
    fieldLaw z (phase A) (a • E) = a • fieldLaw z (phase A) E := by
  unfold fieldLaw
  rw [map_smul, smul_add, smul_comm (z - 1)]

/-- This is the inhomogeneous equation needed for differentiating in z.
A prescribed current source is absorbed by shifting the applied field. -/
theorem driven (A : Set T) [Fact (MeasurableSet A)] {z : ℂ} (hz : z ∈ Ω) (E : W) :
    ∃ D ∈ G, ∃ K ∈ Gᗮ,
      fieldLaw z (phase A) D - K = -(phase A).starProjection E := by
  have hn : z ≠ 0 := by
    intro h
    subst z
    simp [Ω, slit] at hz
  let R := z⁻¹ • (phase A).starProjection E
  have hr : R ∈ phase A := (phase A).smul_mem _ ((phase A).starProjection_apply_mem _)
  have he : fieldLaw z (phase A) R = (phase A).starProjection E := by
    rw [fieldLaw, Submodule.starProjection_eq_self_iff.mpr hr, sub_smul, one_smul,
      add_sub_cancel]
    exact smul_inv_smul₀ hn _
  obtain ⟨_,_,hb⟩ := hilbert (H := W) z hz
  obtain ⟨U,hU,hK,_⟩ := hb G (phase A) R
  refine ⟨U-R,hU,fieldLaw z (phase A) U,hK,?_⟩
  rw [fieldLaw_sub, he]
  abel

theorem differentiable_current {A : Set T} (ha : MeasurableSet A) {e : Vec}
    {E J : ℂ → W} (h : ∀ z ∈ Ω, Solves A z e (E z) (J z)) :
    DifferentiableOn ℂ J Ω := by
  let : Fact (MeasurableSet A) := ⟨ha⟩
  intro z hz
  obtain ⟨D,hD,K,hK,hDK⟩ := driven A hz (E z)
  suffices has : HasDerivAt J K z from has.differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hb⟩ := residual z hz
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc' := nearby (r := (z,e)) hz (div_pos hε hc)
  have hlocal := (show Continuous (fun w : ℂ => (w,e)) by fun_prop).tendsto z
  filter_upwards [hlocal.eventually hc', open_omega.mem_nhds hz] with w hne hw
  have hsol := h w hw
  have hsmall : ‖E z - E w‖ < ε / c :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hne A ha (h z hz) hsol)
  let X := E w - (w - z) • D
  let Y := J w - (w - z) • K
  have hX : X - load e ∈ G := by
    unfold X
    rw [sub_right_comm]
    exact G.sub_mem hsol.1 (G.smul_mem _ hD)
  have hY : Y ∈ Gᗮ := Gᗮ.sub_mem hsol.2.1 (Gᗮ.smul_mem _ hK)
  have hdis : fieldLaw z (phase A) X - Y =
      (z-w) • (phase A).starProjection (E w - E z) := by
    unfold X Y
    rw [fieldLaw_sub, law_smul, fieldLaw_eq hsol.2.2,
      sub_sub_sub_comm, ← smul_sub, law_diff, hDK, map_sub]
    module
  have herr : ‖J z - Y‖ ≤ c * ‖fieldLaw z (phase A) X - Y‖ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hb A e X Y hX hY _ _ (h z hz))
  rw [hdis, norm_smul, norm_sub_rev z w] at herr
  have hproj := (phase A).norm_starProjection_apply_le (E w - E z)
  rw [norm_sub_rev (E w) (E z)] at hproj
  have hbound := (le_div_iff₀ hc).mp (hproj.trans hsmall.le)
  change ‖J w - J z - (w-z) • K‖ ≤ ε * ‖w-z‖
  rw [sub_right_comm, norm_sub_rev]
  exact herr.trans (by
    rw [← mul_assoc, mul_assoc, mul_comm ‖w-z‖, ← mul_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

theorem differentiable_mean {A : Set T} (ha : MeasurableSet A) {e : Vec}
    {E J : ℂ → W} (h : ∀ z ∈ Ω, Solves A z e (E z) (J z)) (i : Fin 3) :
    DifferentiableOn ℂ (fun z => mean (J z) i) Ω := by
  intro z hz
  simp only [mean_inner]
  exact (innerSL ℂ (axis i (mode 0))).differentiableAt.comp_differentiableWithinAt
    z (differentiable_current ha h z hz)

theorem realizes_analytic {f : ℝ} {s : ℂ → ℂ} (h : Realizes f s) :
    DifferentiableOn ℂ s Ω := by
  obtain ⟨A,hA,hlim⟩ := h
  obtain ⟨E,J,hsol,hconv⟩ := hlim (fun _ => 1)
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z => mean (J n z) 0) Ω :=
    Eventually.of_forall fun n => differentiable_mean (hA n).1 (hsol n) 0
  simpa only [mul_one] using (hconv 0).differentiableOn hd open_omega

end Milton.P3
