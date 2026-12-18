import Milton.P9.SpokeGroup
import Milton.P9.PacketAdjust

/-!
# Cancellation at the connection regions

At each face the two discrepancies and one connector load have zero
resultant and zero torque about their common virtual point. At the hub
the opposite loads have vanishing total resultant by the design and
zero torque by symmetry of the transfer matrix. The actual correction
can therefore be made on each connected corridor separately.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 Set Filter Topology
open scoped ContDiff
variable {d M : ℕ} {κ : Type} {B w b c : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d}
  (Q : Placement P M L)

theorem corrections [Fintype κ] :
    ∃ b c : ℝ, 0 < c ∧ c+c+c ≤ b ∧ (d:ℝ)*c ≤ b ∧ ∀ l, Adjusts (Q.K l) (Q.T l) b := by
  have hu : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ l, Adjusts (Q.K l) (Q.T l) b :=
    eventually_all.mpr fun l => adjusts_small (Q.path.opened l) (Q.path.connected l)
      (Q.path.compact l) (Q.path.inside l)
  have hp : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,ha⟩ := (hp.and hu).exists
  let c := b/((d:ℝ)+3)
  have hc : 0 < c := by unfold c; positivity
  have he : ((d:ℝ)+3)*c = b := mul_div_cancel₀ b (by positivity)
  refine ⟨b,c,hc,?_,?_,ha⟩
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hc.le]
  · linarith

theorem adjust (hc : c+c+c ≤ b) (hv : (d:ℝ)*c ≤ b)
    (ha : ∀ l, Adjusts (Q.K l) (Q.T l) b)
    (k : κ) (D : Design R S) (η : ℝ)
    (g : Bool → Fin d → X d → X d) (f t : Fin d → X d → X d)
    (hg : ∀ a i, Packet (Q.K (k,some i)) c (facePoint M i)
      ((M:ℝ)^(d-1) • η • column (D.delta a) i) (g a i))
    (hf : ∀ i, Packet (Q.K (k,none)) c (facePoint M i) (column (D.transfer M η) i) (f i))
    (ht : ∀ i, Packet (Q.K (k,some i)) c (facePoint M i) (-(column (D.transfer M η) i)) (t i)) :
    ∃ u : Field d, ContDiff ℝ ∞ u ∧ tsupport u ⊆ Q.extra ∧ (∀ x, ‖u x‖ ≤ d+1) ∧
      ∀ x, divStress u x = -((∑ i, f i x) + ∑ i, (g false i x + g true i x + t i x)) := by
  let h := fun l : Option (Fin d) =>
    match l with
    | none => fun x => ∑ i, f i x
    | some i => fun x => g false i x + g true i x + t i x
  have he (l) : Packet (Q.K (k,l)) b 0 0 (h l) := by
    cases l with
    | none => exact (Packet.hub (D.transfer_total M η) hf).mono hv
    | some i =>
      have hp := ((hg false i).add (hg true i)).add (ht i)
      exact (hp.balance (by rw [← D.transfer_split,add_neg_cancel])).mono hc
  have hi (l) : Q.T (k,l) ⊆ Q.extra :=
    subset_closure.trans (subset_iUnion Q.closed (k,l))
  exact correct_packets (fun i => ha (k,i)) hi h he

end Milton.P9.Placement
