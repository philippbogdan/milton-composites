import Milton.P8.RigidPhysical

/-!
The displacement correction is identically zero away from one
open neighborhood. Its derivative is therefore zero there except
possibly on the null frontier. Bounding every entry gives the
required small integral of the full squared gradient.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped NNReal

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {D : Network L E b}
variable {c : Cell d} {H : V d} {U : Set (X d)} {w : X d → X d} {K : ℝ≥0}

theorem zero_jac (hz : ∀ x ∉ U, w x = 0) (hr : c.avg (frontier U) = 0) :
    ∀ᵐ x ∂c.avg, x ∉ U → jac w x = 0 := by
  have he : ∀ᵐ x ∂c.avg, x ∉ frontier U := ae_iff.mpr (by simpa using hr)
  filter_upwards [he] with x hx hx'
  have ho : x ∈ (closure U)ᶜ := fun h => hx ⟨h,fun hi => hx' (interior_subset hi)⟩
  have hc : w =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with y hy
    exact hz y fun h => hy (subset_closure h)
  ext i j
  simp [jac,hc.fderiv_eq,fderiv_const_apply]

theorem jac_squared (hw : LipschitzWith K w) (x : X d) :
    (∑ i, ∑ j, (jac w x i j)^2) ≤ ((d:ℝ)*K)^2 := by
  have hb (i j : Fin d) : (jac w x i j)^2 ≤ (K:ℝ)^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans
      ((norm_le_pi_norm _ i).trans (jac_norm_le hw x))) _
  apply le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  ring

theorem localized_energy (hw : LipschitzWith K w) (ho : MeasurableSet U)
    (hz : ∀ᵐ x ∂c.avg, x ∉ U → jac w x = 0) :
    (∫ x, ∑ i, ∑ j, (jac w x i j)^2 ∂c.avg) ≤ c.avg.real U * ((d:ℝ)*K)^2 := by
  let B := ((d:ℝ)*K)^2
  have hi : Integrable (U.indicator (fun _ => B)) c.avg :=
    (integrable_const _).indicator ho
  have hm (i j : Fin d) : Integrable (fun x => (jac w x i j)^2) c.avg :=
    (memLp_entry (jac_lipschitz_mem c hw) i j).integrable_sq
  have he : (∫ x, U.indicator (fun _ => B) x ∂c.avg) = c.avg.real U * B :=
    integral_indicator_const _ ho
  apply le_trans _ he.le
  apply integral_mono_ae (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hm i j) hi
  filter_upwards [hz] with x hx
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu]
    exact jac_squared hw x
  · simp only [indicator_of_notMem hu,hx hu,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,le_refl]

theorem energy_choice (ε A : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ * A^2 ≤ ε^2 := by
  have h : 0 < A^2 + 1 := by positivity
  let δ := min ε (ε^2 / (A^2 + 1))
  have hδ : 0 < δ := lt_min hε (by positivity)
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans
    ((le_div_iff₀ h).mp (min_le_right _ _))

theorem Recovers.estimate {C ε : ℝ} (h : Recovers D N H (C * ‖H‖)) (hN : 0 < (N:ℝ))
    (hC : 0 ≤ C)
    (ha : (periodMeasure L).real (physical L hN '' zone d k N) *
      ((d:ℝ) * C * ‖L.symm.toContinuousLinearMap‖)^2 ≤ ε^2)
    (ho : IsOpen (physical L hN '' zone d k N))
    (hr : periodMeasure L (frontier (physical L hN '' zone d k N)) = 0) :
    ∃ w G, weakGradient (D.cell hN) w G ∧
      (∀ᵐ x ∂(D.cell hN).avg, x ∉ (D.cell hN).solid → H + sym (G x) = 0) ∧
      (∀ x ∉ physical L hN '' zone d k N, w x = 0) ∧
      (∀ᵐ x ∂(D.cell hN).avg, x ∉ physical L hN '' zone d k N → G x = 0) ∧
      (∫ x, ∑ i, ∑ j, (G x i j)^2 ∂(D.cell hN).avg) ≤ ε^2 * ‖H‖^2 := by
  obtain ⟨w,hp,hl,hw,hz⟩ := h.physical_field hN (by positivity)
  have hj := zero_jac (c := D.cell hN) hw hr
  refine ⟨w,jac w,weakGradient_lipschitz _ hl hp,hz,hw,hj,?_⟩
  refine (localized_energy hl ho.measurableSet hj).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (sq_nonneg ‖H‖))
  apply le_of_eq
  change (periodMeasure L).real (physical L hN '' zone d k N) *
    ((d:ℝ) * (C * ‖H‖ * ‖L.symm.toContinuousLinearMap‖))^2 = _
  ring

end Milton.P8.Rigid
