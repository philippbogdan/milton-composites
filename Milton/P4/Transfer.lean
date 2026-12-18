import Milton.P4.Partition
import Milton.P4.Spread

/-!
# Transfer of the coarse data from one chamber

Subtract the constant means before multiplying a fine copy by the
chamber mask. Their projections cancel only after summing all images.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Partition Motion
open scoped Milton.P6 InnerProductSpace Classical

def Chamber (S : Set T) := ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ S

def diagonal (f : H) : Ix → W := fun i => axis i f

def rotate (f : H) : H := ∑ r : Motion, r.pull f

theorem rotate_mean (f : H) : ⟪mode 0,rotate f⟫_ℂ = 48 * ⟪mode 0,f⟫_ℂ := by
  have hm (r : Motion) : ⟪mode 0,r.pull f⟫_ℂ = ⟪mode 0,f⟫_ℂ := by
    have h₀ : r.pull (mode 0) = mode 0 := by
      rw [Motion.pull_mode]
      congr 1
      funext i
      simp [act]
    simpa only [h₀] using r.pull.inner_map_map (mode 0) f
  rw [rotate, inner_sum]
  simp only [hm, Finset.sum_const, Finset.card_univ, Motion.card, nsmul_eq_mul, Nat.cast_ofNat]

theorem spread_diagonal (f : H) : spread (diagonal f) = diagonal (rotate f) :=
  funext fun i => spread_diag f i

theorem spread_lin (a : ℝ) (v : Ix → W) :
    spread (fun i => a • v i) = fun i => a • spread v i :=
  spread.map_smul_of_tower a v

theorem spread_sub (v w : Ix → W) :
    spread (fun i => v i - w i) = fun i => spread v i - spread w i :=
  map_sub spread v w

theorem spread_transform (v : Ix → W) :
    spread (fun i => G.starProjection (v i)) = fun i => G.starProjection (spread v i) :=
  funext (spread_proj v)

variable {S A : Set T} {V W' : Ix → W} {f : H}

theorem spread_mask [Fact (MeasurableSet A)] (hs : Chamber S) (ha : A ⊆ S) :
    spread (diagonal (mask A)) = diagonal (mask (saturation A)) :=
  funext (spread_axis hs ha)

theorem full_mask (hs : Chamber S) (hm : MeasurableSet S) :
    mask (saturation S) = mode 0 := by
  rw [mode_zero]
  apply Lp.ext
  filter_upwards [indicator2_ae (measurable_saturation hm), hs,
    Lp.coeFn_const 2 (volume : Measure T) (1:ℂ)] with x he hx hc
  have hh : x ∈ saturation S := mem_iUnion.mpr hx.exists
  rw [mask, he, hc, ite_eq_left hh]
  rfl

theorem spread_unit [hm : Fact (MeasurableSet S)] (hs : Chamber S) :
    spread (diagonal (mask S)) = dir := by
  rw [spread_mask hs (Subset.refl S), full_mask hs hm.out]
  exact funext fun i => (load_basis i).symm

theorem spread_energy (hs : Chamber S) (hm : MeasurableSet S)
    (hv : ∀ i, V i ∈ phase S) :
    energy (spread V) = 48 * energy V := by
  let _ : Fact (MeasurableSet S) := ⟨hm⟩
  exact spread_norm hs fun i => Submodule.starProjection_eq_self_iff.mpr (hv i)

theorem energy_plus (v w : Ix → W) :
    energy (v+w) = energy v + 2 * pair v w + energy w := by
  simp only [energy, Pi.add_apply, norm_add_sq_real, pair, Finset.sum_add_distrib, Finset.mul_sum]

theorem spread_pair (hs : Chamber S) (hm : MeasurableSet S)
    (hv : ∀ i, V i ∈ phase S) (hw : ∀ i, W' i ∈ phase S) :
    pair (spread V) (spread W') = 48 * pair V W' := by
  have hh := spread_energy hs hm (V := V+W') fun i => (phase S).add_mem (hv i) (hw i)
  rw [map_add, energy_plus, energy_plus, spread_energy hs hm hv, spread_energy hs hm hw] at hh
  linarith only [hh]

theorem spread_trace (hs : Chamber S) (hm : MeasurableSet S)
    (hv : ∀ i, V i ∈ phase S) : pair dir (spread V) = 48 * pair dir V := by
  let _ : Fact (MeasurableSet S) := ⟨hm⟩
  have hh := spread_pair hs hm (V := diagonal (mask S)) (axis_mask_mem hm) hv
  rw [spread_unit hs] at hh
  rw [hh]
  refine congrArg (fun a : ℝ => 48*a) ?_
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  have h : diagonal (mask S) i = (phase S).starProjection (dir i) :=
    (phase_single S i).symm
  rw [h,proj_pair,Submodule.starProjection_eq_self_iff.mpr (hv i)]

theorem rotate_norm (hs : Chamber S) (hm : MeasurableSet S)
    (hf : ∀ i, axis i f ∈ phase S) : ‖rotate f‖^2 = 48 * ‖f‖^2 := by
  have h := spread_energy hs hm (V := diagonal f) hf
  rw [spread_diagonal] at h
  simp only [energy, diagonal, LinearIsometry.norm_map, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h]

theorem masked_proj [Fact (MeasurableSet S)] (hs : Chamber S) (a : ℝ) :
    spread (fun i => G.starProjection (a • axis i (mask S))) = 0 := by
  change spread (fun i => G.starProjection (a • diagonal (mask S) i)) = 0
  rw [spread_transform, spread_lin, spread_unit hs]
  exact funext fun i => G.starProjection_apply_eq_zero_iff.mpr (smul_div (load_mem _) _)

/-- The residuals on one chamber, measured before taking all images. -/
structure Coarse (L b : ℝ) (p : Partition) : Prop where
  clean : Clean L p
  chamber : Chamber p.region
  err : ∀ i, ‖p.field Label.F i - axis i (mask p.region) -
    G.starProjection (axis i (p.scalar (fun l => l.F.trace)) -
      (3:ℝ) • axis i (mask p.region))‖ ≤ b^2/48
  sol : ∃ a : ℝ, ∀ i, ‖G.starProjection
    (p.field Label.U i - a • axis i (mask p.region))‖ ≤ b^2/48

variable {L b : ℝ} {p : Partition}

namespace Coarse

theorem compatibility (h : Coarse L b p) (i : Ix) :
    ‖compatibleError (spread (p.field Label.F)) (rotate (p.scalar trP))
      (rotate (p.scalar trU)) i‖ ≤ b^2 := by
  let _ : Fact (MeasurableSet p.region) := ⟨h.clean.meas⟩
  let v := diagonal (mask p.region)
  let w := diagonal (p.scalar (fun l => l.F.trace))
  let R := fun j => p.field Label.F j - v j - G.starProjection (w j - (3:ℝ) • v j)
  have he : spread R = compatibleError (spread (p.field Label.F)) (rotate (p.scalar trP))
      (rotate (p.scalar trU)) := by
    have hm : spread (fun j => G.starProjection (w j - (3:ℝ) • v j)) =
        fun j => G.starProjection (axis j (rotate (p.scalar trP) + rotate (p.scalar trU))) := by
      simp only [map_sub, spread_sub, v, diagonal]
      rw [masked_proj h.chamber, spread_transform w]
      unfold w
      rw [spread_diagonal, trace_sum]
      simp only [Pi.zero_apply, sub_zero, diagonal, rotate, map_add, Finset.sum_add_distrib]
    unfold R
    rw [spread_sub, spread_sub, hm]
    unfold v
    rw [spread_unit h.chamber]
    rfl
  rw [← he]
  exact (spread_bound (v := R) h.err i).trans (by linarith)

theorem solenoidal (h : Coarse L b p) (i : Ix) :
    ‖G.starProjection (spread (p.field Label.U) i)‖ ≤ b^2 := by
  let _ : Fact (MeasurableSet p.region) := ⟨h.clean.meas⟩
  obtain ⟨a,ha⟩ := h.sol
  have hh := spread_bound ha i
  simp only [map_sub, spread_sub] at hh
  rw [masked_proj h.chamber, Pi.zero_apply, sub_zero, spread_proj] at hh
  linarith only [hh]

theorem compatible (h : Coarse L b p) (hL : 0 ≤ L) :
    Compatible b L (48 * p.total trP) (48 * p.total trU) (48 * p.total signed)
      (rotate (p.scalar trP)) (rotate (p.scalar trU))
      (spread (p.field Label.F)) (spread (p.field Label.U)) := by
  have hp := h.clean
  have hm := hp.meas
  have hs := h.chamber
  have hr := volume_chamber hs hm
  have hnorm (f : Label → ℝ) (hf : ∀ l, Label.Valid L l → |f l| ≤ L) :
      ‖rotate (p.scalar f)‖ ≤ L := by
    refine le_of_sq_le_sq ?_ hL
    rw [rotate_norm hs hm (hp.scalar_mem f)]
    linarith only [hp.norm_scalar hf, congrArg (L^2 * ·) hr]
  have hu := hp.field_mem Label.U
  refine ⟨h.compatibility, h.solenoidal, ?_, hnorm trP (fun _ hl => hl.traceP),
    hnorm trU (fun _ hl => hl.traceU), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine le_of_sq_le_sq ((component_sq _ _).trans ?_) hL
    rw [spread_energy hs hm hu]
    linarith only [hp.size, congrArg (L^2 * ·) hr]
  · rw [spread_trace hs hm (hp.field_mem _), hp.meanF, mul_add]
  · rw [spread_trace hs hm hu, hp.field_trace]
    rfl
  · rw [spread_pair hs hm (hp.field_mem _) hu, spread_energy hs hm hu, hp.moment]
  · rw [rotate_mean, hp.scalar_mean]
    push_cast
    rfl
  · rw [rotate_norm hs hm (hp.scalar_mem _), spread_energy hs hm hu, hp.signed_area]
    ring

end Coarse
end Milton.P4.Spatial
