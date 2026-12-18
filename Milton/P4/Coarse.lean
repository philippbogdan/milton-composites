import Milton.P4.Approximation

/-!
# A single finite coarse partition

The selected traces determine the loading parameter. The exact
averaged area retains the strict sign in the sampled partition.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix Patch Partition Filter
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius Topology

theorem coarse_data {L b x : ℝ} (d : Design L b x) (hb : 0 < b) :
    ∃ p : Partition, Coarse L b p ∧
      2*b ≤ 48 * p.total trU ∧ 48 * p.total trU ≤ 1/2 ∧ 48 * p.total signed ≤ -64*x := by
  obtain ⟨S,hm,hs⟩ := exists_chamber
  have hη : 0 < tolerance b := by unfold tolerance; positivity
  have h₁ := calibrate d.smooth d.matched d.κ d.α hm hη
  have h₂ := chamber_mass hs hm d.ρ d.radius.1 d.radius.2
  obtain ⟨n, ⟨A,B,τ,h⟩, hvol⟩ := (h₁.and h₂).exists
  let π := Potential.q ∘ dilated n
  let D := {x : T | ‖π x‖ < d.ρ}
  let F := gradientMatrix d.ψ
  let K := fun z => d.κ • stress d.α (F z)
  have hmπ : Measurable π := Potential.q_measurable.comp (dilate_preserving 0 n).measurable
  have hd : MeasurableSet D := measurableSet_lt hmπ.norm measurable_const
  have hπ (s) : π s ∈ Potential.cube := Potential.q_mem _
  have hf : Continuous F := continuous_const.add (Potential.hess_continuous d.smooth)
  have hk : Continuous K := by
    unfold K stress
    exact (continuous_const (y := d.κ)).smul
      ((continuous_const (y := d.α • (1:Mat))).sub
        (hf.sub (continuous_const (y := (1:Mat)))).matrix_adjugate)
  have hw : Choices L b d.loss d.gain (tolerance b) (F ∘ π) (K ∘ π) D :=
    ⟨fun z => d.size _ (hπ z), fun z => d.choose _ (hπ z)⟩
  obtain ⟨p,hp⟩ := sample_compact (show IsCompact Potential.cube from isCompact_Icc)
    π hmπ hπ F K hf hk hw hm hd d.nonneg hη hη
  refine ⟨p,hp.coarse hs h hη ?_,?_,?_,?_⟩
  · unfold tolerance
    linarith only [sq_nonneg b]
  · have hh := hp.avg
    rw [volume_chamber hs hm] at hh
    linarith only [hh]
  · have hh := hp.cap
    rw [volume_chamber hs hm] at hh
    linarith only [hh]
  · have hh := hp.area
    rw [volume_chamber hs hm] at hh
    change d.ρ^3/96 ≤ volume.real (S ∩ D) at hvol
    linarith only [hh, d.area, mul_le_mul_of_nonneg_left hvol d.nonneg]

end Milton.P4.Spatial
