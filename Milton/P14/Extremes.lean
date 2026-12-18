import Milton.P14.Axes
import Milton.Common.Lamination
import Milton.Common.RotateCell

/-!
Both shifted harmonic endpoints are attained by the exact-fraction closure.
The same construction works when the endpoint bulks coincide.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Set MeasureTheory
open scoped Classical

variable {d : ℕ} {κ₁ μ₁ κ₂ μ₂ f : ℝ}

theorem complement_layout {W : Density d} (h : twoPhase d κ₁ μ₁ κ₂ μ₂ f W) :
    twoPhase d κ₂ μ₂ κ₁ μ₁ (1-f) W := by
  obtain ⟨A,hA,hf,rfl⟩ := h
  refine ⟨Aᶜ,hA.compl,?_,?_⟩
  · rw [measureReal_compl₀ hA]
    simp [hf]
  · funext σ x F
    by_cases hx : x ∈ A <;> simp [hx]

theorem swap_layout (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f : ℝ) :
    twoPhase d κ₂ μ₂ κ₁ μ₁ (1-f) = twoPhase d κ₁ μ₁ κ₂ μ₂ f := by
  funext W
  apply propext
  refine ⟨fun h => ?_,complement_layout⟩
  simpa only [sub_sub_cancel] using complement_layout h

theorem first_pure (hd : 0 < d) (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁)
    (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    localPair d κ₁ μ₁ ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ 1) := by
  have h := (twoPhase_good_stable hd hk₁ hμ₁ hk₂ hμ₂ 1).1
  apply pairs_constant (bounds_of_good h).2.2 (local_inverses hd hk₁ hμ₁)
  refine ⟨univ, MeasurableSet.univ.nullMeasurableSet, by simp, ?_⟩
  funext σ x F
  simp [isoCost_quad]

theorem twoPhase_steps (hd : 0 < d) (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁)
    (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    LayerSteps (fun r => pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ r)) (localPair d κ₂ μ₂) := by
  have hb : localPair d κ₂ μ₂ ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ 0) := by
    rw [← swap_layout, sub_zero]
    exact first_pure hd hk₂ hμ₂ hk₁ hμ₁
  intro r p hp k hk t ht
  simpa only [mul_zero, add_zero] using
    twoPhase_layer hd hk₁ hμ₁ hk₂ hμ₂ hp hb hk ht

theorem host_second (hd : d = 2 ∨ d = 3) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    ∃ M, admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f)
      (shifted f κ₁ κ₂ (bulkShift d μ₂)) M := by
  have hd₀ : 0 < d := by omega
  have h (r) := bounds_of_good (twoPhase_good_stable hd₀ hk₁ hμ₁ hk₂ hμ₂ r).1
  obtain ⟨p,hp,he⟩ := hydro_coating (by omega : 2 ≤ d) hf hk₁ hk₂ hμ₂
    (twoPhase_steps hd₀ hk₁ hμ₁ hk₂ hμ₂) (fun r => (h r).2.1)
    (first_pure hd₀ hk₁ hμ₁ hk₂ hμ₂)
  apply isotropicOfHydro hd (h f).1 (h f).2.1 (rotationStable_twoPhase d κ₁ μ₁ κ₂ μ₂ f)
    (twoPhase_mixable hd₀ hk₁ hμ₁ hk₂ hμ₂ f) hp
  rw [hydro_eq_eye, map_smul, he, smul_comm]

theorem host_first (hd : d = 2 ∨ d = 3) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    ∃ M, admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f)
      (shifted f κ₁ κ₂ (bulkShift d μ₁)) M := by
  have hg : 1-f ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hf.2, sub_le_self _ hf.1⟩
  simpa only [swap_layout, shifted_swap] using host_second hd hg hk₂ hμ₂ hk₁ hμ₁

theorem extreme_bulks (hd : d = 2 ∨ d = 3) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    (∃ M, admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f)
      (shifted f κ₁ κ₂ (bulkShift d (min μ₁ μ₂))) M) ∧
    (∃ M, admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f)
      (shifted f κ₁ κ₂ (bulkShift d (max μ₁ μ₂))) M) := by
  have h₁ := host_first hd hf hk₁ hμ₁ hk₂ hμ₂
  have h₂ := host_second hd hf hk₁ hμ₁ hk₂ hμ₂
  rcases le_total μ₁ μ₂ with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨h₁,h₂⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨h₂,h₁⟩

end Milton.P14
