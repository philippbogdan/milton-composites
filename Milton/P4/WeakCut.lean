import Milton.P6.Cuts

/-!
A tuned periodic cut still samples each fixed integrable test with
the prescribed fraction. The parent can be any measurable region.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set
open scoped Topology Classical Milton.P6 ENNReal

private theorem int_lipschitz (B : Set T) :
    LipschitzWith 1 (fun f : Lp ℝ 1 (volume : Measure T) => ∫ x in B, f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have hs : (∫ x in B, (f-g) x) = (∫ x in B, f x) - ∫ x in B, g x := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g))]
    exact integral_sub (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn
  rw [← hs, L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn _).norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem weak_of_inter {A : ℕ → Set T} {S : Set T} {θ : ℝ}
    (h : ∀ B : Set T, MeasurableSet B →
      Tendsto (fun n => volume.real (A n ∩ B)) atTop (𝓝 (θ * volume.real (S ∩ B))))
    (C : T → ℝ) (hC : Integrable C volume) :
    Tendsto (fun n => ∫ x in A n, C x) atTop (𝓝 (θ * ∫ x in S, C x)) := by
  refine Integrable.induction (fun f => Tendsto (fun n => ∫ x in A n, f x)
    atTop (𝓝 (θ * ∫ x in S, f x))) ?_ ?_ ?_ ?_ hC
  · intro c B hB _
    simpa only [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_assoc]
      using (h B hB).mul_const c
  · intro f g _ hf hg h₁ h₂
    simpa only [Pi.add_apply, integral_add hf.integrableOn hg.integrableOn, mul_add]
      using h₁.add h₂
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun n => int_lipschitz (A n))).equicontinuous
      |>.isClosed_setOfPred_tendsto (continuous_const.mul (int_lipschitz S).continuous)
  · intro f g hfg _ hf
    have he (B : Set T) : (∫ x in B, f x) = ∫ x in B, g x :=
      integral_congr_ae (ae_restrict_of_ae hfg)
    simpa only [he] using hf

private theorem inter_error {U V B : Set T}
    (hV : MeasurableSet V) (hB : MeasurableSet B) (huv : V ⊆ U) :
    |volume.real (U ∩ B) - volume.real (V ∩ B)| ≤ |volume.real U - volume.real V| := by
  have h : V ∩ B ⊆ U ∩ B := inter_subset_inter_left B huv
  rw [← measureReal_sdiff h (hV.inter hB), ← measureReal_sdiff huv hV,
    abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hx => ⟨hx.1.1, fun hv => hx.2 ⟨hv, hx.1.2⟩⟩

/-- Exact width cuts preserve weak limits, including signed integrable tests. -/
theorem adjusted_integral {d : Fin 3 → ℤ} (hd : d ≠ 0)
    {S : Set T} (hS : MeasurableSet S) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (r : ℕ → ℝ) (hr : ∀ n, volume.real (slice d n S (r n)) = θ * volume.real S)
    (C : T → ℝ) (hC : Integrable C volume) :
    Tendsto (fun n => ∫ x in S \ slice d n S (r n), C x)
      atTop (𝓝 ((1-θ) * ∫ x in S, C x)) := by
  have hw (B : Set T) (hB : MeasurableSet B) :
      Tendsto (fun n => volume.real (slice d n S (r n) ∩ B))
        atTop (𝓝 (θ * volume.real (S ∩ B))) := by
    have hm : Tendsto (fun n => volume.real (slice d n S θ ∩ B))
        atTop (𝓝 (θ * volume.real (S ∩ B))) := by
      have eq (n : ℕ) : slice d n S θ ∩ B = slice d n (S ∩ B) θ := inter_right_comm S _ B
      simpa only [eq, sub_add_cancel, zero_add] using
        (slice_volume_tendsto hd (hS.inter hB) hθ).add_const (θ * volume.real (S ∩ B))
    have hc : Tendsto (fun n => volume.real (slice d n S (r n) ∩ B) -
        volume.real (slice d n S θ ∩ B)) atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ (by simpa only [abs_zero] using (slice_volume_tendsto hd hS hθ).abs)
      intro n
      rw [Real.norm_eq_abs, ← hr n]
      rcases le_total (r n) θ with h|h
      · rw [abs_sub_comm]
        exact inter_error (measurable_slice hS _ _ _) hB
          (slice_mono _ _ _ h)
      · rw [abs_sub_comm (volume.real (slice d n S θ))]
        exact inter_error (measurable_slice hS _ _ _) hB
          (slice_mono _ _ _ h)
    simpa only [sub_add_cancel, zero_add] using hc.add hm
  have eq (n : ℕ) : (∫ x in S \ slice d n S (r n), C x) =
      (∫ x in S, C x) - ∫ x in slice d n S (r n), C x :=
    setIntegral_sdiff (measurable_slice hS d n (r n)) hC.integrableOn inter_subset_left
  simpa only [eq, sub_mul, one_mul] using (weak_of_inter hw C hC).const_sub (∫ x in S, C x)

end Milton.P4
