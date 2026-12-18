import Milton.P4.Transfer
import Milton.P4.CoatCells
import Milton.P4.Recovery
import Milton.P4.SpreadCost

/-!
# One coated cubic specimen at an exact fraction

The gradient and solenoidal trials below refer to the whole periodic
cell, including the walls of the symmetry chambers.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Partition Motion
open scoped Milton.P6 InnerProductSpace Classical

variable {L b t ξ ε : ℝ} {C : T → ℝ} {p : Partition} {A S : Set T}
  {V Z : Ix → W}

private theorem image_bound (hs : Chamber S) (hm : MeasurableSet S)
    (hv : ∀ i, V i ∈ phase S) (he : ∀ i, ‖V i‖^2 ≤ ε * volume.real S) (i : Ix) :
    ‖spread V i‖^2 ≤ 3*ε := by
  refine (component_sq _ _).trans ?_
  rw [spread_energy hs hm hv]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
     Nat.cast_ofNat, volume_chamber hs hm] at hh
  unfold energy
  linarith only [hh]

theorem spread_add (v w : Ix → W) :
    spread (fun i => v i + w i) = fun i => spread v i + spread w i :=
  map_add spread v w

variable [ha : Fact (MeasurableSet A)] [ht : Fact (MeasurableSet (saturation A))]

private theorem transfer_clip (hs : Chamber S) (hm : MeasurableSet S) (ha' : A ⊆ S)
    (hv : ∀ i, V i ∈ phase S) :
    spread (fun i => (phase A).starProjection (V i)) =
      fun i => (phase (saturation A)).starProjection (spread V i) := by
  let _ : Fact (MeasurableSet S) := ⟨hm⟩
  exact funext (spread_phase hs ha' (fun i => Submodule.starProjection_eq_self_iff.mpr (hv i)))

private theorem projected_test (hp : Clean L p) (hs : Chamber p.region) (ha' : A ⊆ p.region)
    (b t : ℝ) :
    spread (fun i => G.starProjection (test p A (b*t) i)) =
      fun i => jump (phase (saturation A)) (rotate (p.scalar trP)) b t i := by
  let _ : Fact (MeasurableSet p.region) := ⟨hp.meas⟩
  have hh : test p A (b*t) = fun i => diagonal (mask A) i - diagonal (mask p.region) i +
      (b*t) • diagonal (p.scalar trP) i := by
    funext i
    rw [test,map_add,map_sub,map_smul,ofReal_smul]
    rfl
  rw [spread_transform (test p A (b*t)),hh,spread_add,spread_sub,spread_lin,
    spread_mask hs ha',spread_unit hs,spread_diagonal]
  funext i
  have he : G.starProjection (dir i) = 0 :=
    G.starProjection_apply_eq_zero_iff.mpr (load_mem _)
  have hv : (phase (saturation A)).starProjection (dir i) = axis i (mask (saturation A)) :=
    phase_single _ i
  rw [map_add,map_sub,proj_smul,he,sub_zero,jump,first,hv]
  rfl

namespace Filling

theorem transfer (h : Filling L (b*t) (b^3/48) C p A V Z)
    (hp : Clean L p) (hs : Chamber p.region) (i : Ix) :
    ‖jump (phase (saturation A)) (rotate (p.scalar trP)) b t i - spread Z i‖ ≤ b^3 := by
  have hh := spread_bound h.proj i
  rw [spread_sub,projected_test hp hs h.part] at hh
  exact hh.trans (by linarith)

theorem agreement (h : Filling L ξ ε C p A V Z)
    (hp : Clean L p) (hs : Chamber p.region) (i : Ix) :
    (phase (saturation A)).starProjection (spread Z i) =
    ξ • (phase (saturation A)).starProjection
      (spread (p.field Label.F) i - spread (p.field Label.U) i) := by
  have hh := congrArg spread (funext h.onCore)
  rw [transfer_clip hs hp.meas h.part h.inside, spread_lin,
    transfer_clip hs hp.meas h.part (hp.field_mem Label.P)] at hh
  have hP : p.field Label.P = fun j => p.field Label.F j - p.field Label.U j :=
    funext (fieldP p)
  rw [hP,spread_sub] at hh
  exact congrFun hh i

theorem retained (h : Filling L ξ ε C p A V Z)
    (hp : Clean L p) (hs : Chamber p.region) (i : Ix) :
    spread V i ∈ phase (saturation A) := by
  have hh := transfer_clip hs hp.meas h.part (fun j => inside_mono h.part (h.support j))
  have hw : (fun j => (phase A).starProjection (V j)) = V :=
    funext fun j => Submodule.starProjection_eq_self_iff.mpr (h.support j)
  rw [hw] at hh
  exact Submodule.starProjection_eq_self_iff.mp (congrFun hh i).symm

omit ht in
theorem divergence (h : Filling L ξ (b^3/48) C p A V Z) (i : Ix) :
    ‖G.starProjection (spread V i - spread (p.field Label.U) i)‖ ≤ b^3 := by
  have hh := spread_bound h.current i
  rw [spread_transform, spread_sub] at hh
  exact hh.trans (by linarith)

theorem discrepancy (h : Filling L ξ ε C p A V Z)
    (hp : Clean L p) (hs : Chamber p.region) (i : Ix) :
    ‖spread V i - (phase (saturation A)).starProjection (spread (p.field Label.U) i)‖^2
      ≤ 12 * ξ^2 * L^4 := by
  have he (j) : V j - (phase A).starProjection (p.field Label.U j) ∈ phase p.region :=
    inside_mono h.part ((phase A).sub_mem (h.support j) ((phase A).starProjection_apply_mem _))
  have hh := image_bound hs hp.meas he h.shift i
  rw [spread_sub, transfer_clip hs hp.meas h.part (hp.field_mem Label.U)] at hh
  exact hh.trans (by apply le_of_eq; ring)

theorem spill (h : Filling L ξ ε C p A V Z)
    (hp : Clean L p) (hs : Chamber p.region) (i : Ix) :
    ‖rest (phase (saturation A)) (spread (p.field Label.U) i)‖^2
      ≤ 3 * ξ * L^3 := by
  have he (j) : p.field Label.U j - (phase A).starProjection (p.field Label.U j) ∈
      phase p.region :=
    (phase _).sub_mem (hp.field_mem Label.U j)
      (inside_mono h.part ((phase A).starProjection_apply_mem _))
  have hh := image_bound hs hp.meas he h.lost i
  rw [spread_sub,transfer_clip hs hp.meas h.part (hp.field_mem Label.U)] at hh
  exact hh.trans (by apply le_of_eq; ring)

end Filling

omit ha ht in
theorem coated_trials (h : Coarse L b p) (hb : 0 < b) (hf : b ≤ 1/2) (hL : 1 ≤ L)
    (hs : 16 * L * b ≤ 1) (ht₀ : 0 < t) (ht₁ : t ≤ 1/2) (hq : t*(48 * p.total trP) = 1)
    (he : energy (drive t (rotate (p.scalar trU))) ≤ 1) :
    ∃ S : Set T, ∃ _ : Fact (MeasurableSet S), ∃ J : Ix → W,
      Cubic S ∧ volume.real S = 1-b ∧
      ∀ i, Accurate (phase S) b t (4*L^3) i (drive t (rotate (p.scalar trU)) i)
        (spread (p.field Label.U) i) (J i) := by
  let D := drive t (rotate (p.scalar trU))
  have hp := h.clean
  have hm := hp.meas
  let _ : Fact (MeasurableSet p.region) := ⟨hm⟩
  obtain ⟨C,hc,hc',hint,hoff⟩ := spread_cost h.chamber D
  have hL₀ : 0 < L := by linarith
  have hh : b*t*L ≤ b*L := by
    nlinarith only [mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith)
      (mul_nonneg hb.le hL₀.le)]
  obtain ⟨B,hB,V,Z,hv⟩ := fill hp (mul_pos hb ht₀) (by linarith) hc hc'
    (show 0 < b^3/48 by positivity)
  let _ : Fact (MeasurableSet (saturation B)) := ⟨measurable_saturation hB.out⟩
  refine ⟨saturation B, inferInstance, fun i => repaired t (spread V i),
    saturation_cubic _, ?_, ?_⟩
  · rw [volume_saturation h.chamber hB.out hv.part,Motion.card,Nat.cast_ofNat,
      hv.mass,volume_chamber h.chamber hm]
    linarith only [congrArg (b * ·) hq]
  · intro i
    have h₁ := hv.cost
    rw [hint, hoff B hB.out hv.part inferInstance] at h₁
    have h₂ : b*t*L*energy D ≤ b*L :=
      (mul_le_of_le_one_right (show 0 ≤ b*t*L by positivity) he).trans hh
    have h₃ : ‖rest (phase (saturation B)) (D i)‖^2 ≤ b*L + b^3 := by
      refine (component_sq (fun j => rest (phase (saturation B)) (D j)) i).trans ?_
      refine h₁.trans ?_
      exact (add_le_add h₂ (show b^3/48 ≤ b^3 by linarith [pow_pos hb 3]))
    have h₄ : ‖rest (phase (saturation B)) (spread (p.field Label.U) i)‖^2 ≤
        3*b*t*L^3 := by
      exact (hv.spill hp h.chamber i).trans (by apply le_of_eq; ring)
    exact (h.compatible hL₀.le).accurate hb hf ht₀ ht₁ hL (hv.transfer hp h.chamber i)
      (hv.agreement hp h.chamber i) (hv.retained hp h.chamber i) (hv.divergence i)
      (hv.discrepancy hp h.chamber i) h₄ h₃

end Milton.P4.Spatial
