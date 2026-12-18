import Milton.Common.JointCover
import Milton.Common.JointBalance
import Milton.Common.JointTransfer
import Milton.Common.ChordSup
import Milton.Common.ElasticCoeff

/-!
A compactly supported symmetric stress correction on a connected open
region. The uniform constant depends only on that region and the fixed
compact set carrying the loads. No convexity of the region is assumed.
-/
noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Chord.Join
variable {d : ℕ} {A B : Set (X d)} {f g : X d → X d} {τ σ : Field d} {u v : ℝ}

structure Corrects (A : Set (X d)) (f : X d → X d) (u : ℝ) (τ : Field d) : Prop where
  smooth : ContDiff ℝ ∞ τ
  compact : HasCompactSupport τ
  support : tsupport τ ⊆ A
  divergence : ∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = f x i
  bound : ∀ x, ‖τ x‖ ≤ u

theorem Corrects.add (hτ : Corrects A f u τ) (hσ : Corrects B g v σ) :
    Corrects (A ∪ B) (f+g) (u+v) (τ+σ) := by
  refine ⟨hτ.smooth.add hσ.smooth, hτ.compact.add hσ.compact,
    (tsupport_add _ _).trans (union_subset_union hτ.support hσ.support),
    ?_,fun x => (norm_add_le _ _).trans (add_le_add (hτ.bound x) (hσ.bound x))⟩
  intro x i
  change (∑ j, partialX j (fun x => (τ x).val (i,j) + (σ x).val (i,j)) x) = f x i + g x i
  rw [← hτ.divergence, ← hσ.divergence, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => partialX_add
    (contDiff_coeff hτ.smooth i j) (contDiff_coeff hσ.smooth i j) j x

structure Good (A : Set (X d)) : Prop where
  isOpen : IsOpen A
  bounded : Bornology.IsBounded A
  solves : ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b → ∀ f, Load A b f →
    ∃ τ, Corrects A f (C*b) τ

theorem Good.ball (x : X d) {r : ℝ} (hr : 0 < r) : Good (Metric.ball x r) := by
  obtain ⟨C,hC,hs⟩ := chord_correction_sup Metric.isOpen_ball Metric.isBounded_ball
    (convex_ball x r) ⟨x,Metric.mem_ball_self hr⟩
  refine ⟨Metric.isOpen_ball,Metric.isBounded_ball,C,hC,fun b hb f hf => ?_⟩
  obtain ⟨τ,hτ,hc,hst,hdiv,hb'⟩ :=
    hs b hb f hf.smooth hf.support hf.bound hf.balanced.1 hf.balanced.2
  exact ⟨τ,hτ,hc,hst,hdiv,hb'⟩

theorem Good.union (ha : Good A) (hb : Good B) (hi : (A ∩ B).Nonempty) :
    Good (A ∪ B) := by
  obtain ⟨M,hM,htr⟩ := joint_transfer (ha.isOpen.inter hb.isOpen) hi ha.bounded.isCompact_closure
  obtain ⟨S,hS,hA⟩ := ha.solves
  obtain ⟨T,hT,hB⟩ := hb.solves
  refine ⟨ha.isOpen.union hb.isOpen,ha.bounded.union hb.bounded,
    (S+T)*(2+M), by positivity, fun b h₀ f hf => ?_⟩
  obtain ⟨p,q,he,hp,hq⟩ := split_load ha.isOpen hb.isOpen ha.bounded hb.bounded
    (C := M) htr h₀ hf
  have hh : 0 ≤ (2+M)*b := by positivity
  obtain ⟨τ,hτ⟩ := hA _ hh p hp
  obtain ⟨σ,hσ⟩ := hB _ hh q hq
  have h := hτ.add hσ
  rw [he,← add_mul,← mul_assoc] at h
  exact ⟨_,h⟩

end Chord.Join

theorem connected_correction {d : ℕ} {U K : Set (X d)}
    (ho : IsOpen U) (hc : IsConnected U) (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 0 ≤ b → ∀ f : X d → X d, ContDiff ℝ ∞ f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ b) → (∫ x, f x) = 0 →
      (∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ U ∧
        (∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = f x i) ∧
        ∀ x, ‖τ x‖ ≤ C*b := by
  have hloc (x) (hx : x ∈ U) : ∃ A, x ∈ A ∧ A ⊆ U ∧ Chord.Join.Good A := by
    obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx
    exact ⟨_,Metric.mem_ball_self hr,hu,Chord.Join.Good.ball x hr⟩
  obtain ⟨A,hka,hau,hA⟩ := Milton.joint_cover hc hk hku Chord.Join.Good
    (fun _ h => h.isOpen) hloc (fun _ _ ha hb hi => ha.union hb hi)
  obtain ⟨C,hC,h⟩ := hA.solves
  refine ⟨C,hC,fun b hb f hf hs hsup hz hm => ?_⟩
  obtain ⟨τ,hτ⟩ := h b hb f ⟨hf,hs.trans hka,hsup,hz,hm⟩
  exact ⟨τ,hτ.smooth,hτ.compact,hτ.support.trans hau,hτ.divergence,hτ.bound⟩

end Milton.Elastic
