import Milton.P9.NetworkBuild
import Milton.P9.ArrayFields
import Milton.P9.EndMatch

/-!
# The two constructions on one finite arrangement

The universal constants are fixed. Select the collar tolerance using
the chosen period and the chosen correction regions. Then select the
perturbation sufficiently small for every central block, every face
and every connector at once. This fixes a single array for both the
generator fields and every compatible displacement.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
variable {d M : ℕ} {κ : Type} [Fintype κ] {B w A C J η δ : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {s : κ → V d} {p : ℝ → ℝ}
  (Q : Placement P M L)

theorem responses (hd : 2 ≤ d) (hp : ProfileData p) (hC : 0 < C)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ Sweeps d p w P.bar_radius B C ε t)
    (h₁ : A+A ≤ J) (h₂ : max C (B/(w/16)^(d-1)) ≤ J) (h₃ : (d:ℝ)+1 ≤ J)
    (D : ∀ k, Design R (s k))
    (ho : ∀ t : ℝ, 0 < t → ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k,
      Orientation (D k) B η ∧ Aligned (D k) η t)
    (hu : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k a, Supplies (D k) a L M w C A η) :
    ∃ η : ℝ, 0 < η ∧ ∃ h : ∀ k, Orientation (D k) B η,
      ∀ k, ∃ y, BarField L (Q.base D h) (core d M w) (arrayBar (Q.windows D h))
        p (J+(J+J)) (s k) y := by
  obtain ⟨b,c,hc,hb,hv,ha⟩ := Q.corrections
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨ε,hε,he⟩ := (pos.and (scaled_small (2*(M:ℝ)^(d-1)) hc)).exists
  rw [abs_of_pos hε,mul_comm] at he
  obtain ⟨t,ht,hs'⟩ := hs ε hε
  obtain ⟨_,hh⟩ := (ho t ht).exists
  have hsp := Q.connectors hd hp hc D (fun k => (hh k).1.spoke)
  obtain ⟨η,hη,h,hu',hz⟩ := (pos.and ((ho t ht).and (hu.and hsp))).exists
  let hv' := fun k => (h k).1
  refine ⟨η,hη,hv',fun k => ?_⟩
  obtain ⟨σ,F,y,u,hn⟩ := Q.network hC hε hs' hb hv he ha h₁ h₂ h₃ k (D k) (hv' k)
    (h k).2 (hu' k) (hz k)
  exact (Q.array D hv').bar_field (k := k) hn (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem bed (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η)
    (hη : 0 < η) (ho : IsOpen (core d M w)) (hi : core d M w ⊆ openPeriod L)
    (hl : 1 - δ ≤ (periodMeasure L).real (core d M w))
    (hr : (∑ j, (arrayBar (Q.windows D h) j).r ^ d) ≤ δ * volume.real (openPeriod L)) :
    Bed R L (Q.base D h) (core d M w) (baseShift d w) (arrayBar (Q.windows D h)) B δ := by
  have hw := Q.array D h
  exact ⟨Q.compact D h,ho,hi,hw.core_inside.trans hw.bulk_base,hl,
    hw.bar_stay,hw.bar_separated,hw.bar_core,fun j => (hw.fits j.1).slopes j.2,hr,
    Q.motion D h hη⟩

end Milton.P9.Placement
