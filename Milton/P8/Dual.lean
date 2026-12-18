import Milton.P8.Work
import Milton.P8.Tensor

/-!
Weak duality for both extreme phases. The support constraint permits the
work term to be computed either on the whole period or on the solid.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}
variable {A D : Tensor d}

theorem integrable_quad (D : Tensor d) (hz : MemLp z 2 c.avg) :
    Integrable (fun x => quad D (z x)) c.avg :=
  integrable_inner hz (memLp_clm hz D)

theorem dual_work (hz : primal c p F z) (hy : dual c p H y) :
    (∫ x in c.solid, ⟪z x,y x⟫_ℝ ∂c.avg) = ⟪F,H⟫_ℝ := by
  rw [← work hz hy.1, ← integral_indicator₀ (μ := c.avg) c.measurable]
  apply integral_congr_ae
  filter_upwards [hy.2] with x hx
  by_cases h : x ∈ c.solid
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hx h, inner_zero_right]

theorem fenchel (hD : pd D) (F H : V d) :
    2 * ⟪F,H⟫_ℝ - quad D.inverse H ≤ quad D F := by
  have h := (pd_psd hD).2 (F - D.inverse H)
  rw [quad_sub_vec hD.1, apply_inverse hD] at h
  have he : quad D (D.inverse H) = quad D.inverse H := by
    unfold quad
    rw [apply_inverse hD, real_inner_comm]
  rw [he] at h
  linarith

theorem dual_bound_trial (hD : pd D) (hz : primal c p F z) (hy : dual c p H y) :
    2 * ⟪F,H⟫_ℝ - energy c D.inverse y ≤ energy c D z := by
  have hm := (primal_atMean hz).2.1
  have hn := (primal_atMean hy.1).2.1
  have h1 := (integrable_inner hm hn).integrableOn (s := c.solid)
  have h2 := (integrable_quad D.inverse hn).integrableOn (s := c.solid)
  have h3 := (integrable_quad D hm).integrableOn (s := c.solid)
  unfold energy
  rw [← dual_work hz hy, ← integral_const_mul,
    ← integral_sub (h1.const_mul 2) h2]
  exact integral_mono ((h1.const_mul 2).sub h2) h3 (fun x => fenchel hD (z x) (y x))

theorem dual_bound (hD : pd D) (hA : response c p D A) (hy : dual c p H y) (F : V d) :
    2 * ⟪F,H⟫_ℝ - energy c D.inverse y ≤ quad A F := by
  apply (hA.2 F).2
  rintro _ ⟨z,hz,rfl⟩
  exact dual_bound_trial hD hz hy

end Milton.P8
