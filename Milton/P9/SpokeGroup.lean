import Milton.P9.MultiSweep
import Milton.P9.SpokePacket
import Milton.P9.PacketSum
import Milton.P9.CompactMoments

/-!
# The connector groups

Only a small force must be passed to the hub. For each axis, distribute
it over a signed affine combination of straight connectors. This realizes
the desired resultant and couple, even though the virtual point need not
belong to the chamber. Choose the perturbation after the affine weights,
the local stresses and their bounds have all been fixed.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set Filter Topology
variable {d M : ℕ} {κ : Type} {B w c : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d}
  {p : ℝ → ℝ}

namespace Design
variable (D : Design R S) (M : ℕ) (η : ℝ)

def transfer : V d := (M:ℝ)^(d-1) • η • (D.delta false + D.delta true)

theorem transfer_total : (∑ i, column (D.transfer M η) i) = 0 := by
  simp only [transfer,column_smul,column_add,← Finset.smul_sum,Finset.sum_add_distrib,
    D.balanced,add_zero,smul_zero]

theorem transfer_axis (i : Fin d) : column (D.transfer M η) i =
    η • (((M:ℝ)^(d-1) * D.weight i) • D.spoke i) := by
  rw [transfer,column_smul,column_smul,column_add,D.force,smul_comm ((M:ℝ)^(d-1)) η]
  rw [smul_smul ((M:ℝ)^(d-1)) (D.weight i)]

theorem transfer_split (i : Fin d) : column (D.transfer M η) i =
    (M:ℝ)^(d-1) • η • column (D.delta false) i +
    (M:ℝ)^(d-1) • η • column (D.delta true) i := by
  rw [transfer,column_smul,column_smul,column_add,smul_add,smul_add]

end Design

theorem scaled_small (A : ℝ) (hc : 0 < c) : ∀ᶠ η : ℝ in 𝓝[>] 0, |η| *A ≤ c := by
  have h : Continuous (fun η : ℝ => |η| *A) := continuous_id.abs.mul continuous_const
  have hh : ∀ᶠ η : ℝ in 𝓝 0, |η| *A < c :=
    (h.tendsto 0).eventually (gt_mem_nhds (by simpa using hc))
  exact (hh.mono fun _ he => he.le).filter_mono nhdsWithin_le_nhds

namespace Placement
open Pitch

theorem connector (Q : Placement P M L) (hd : 2 ≤ d) (hp : ProfileData p) (hc : 0 < c)
    (k : κ) (D : Design R S) (i : Fin d) (hm : ‖D.spoke i‖ ≤ B) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ (y : Option (Fin d) → Field d) (f g : X d → X d),
        (∀ n, (Q.spoke k D (i,n)).Carries B p 1 (y n)) ∧
        Packet (Q.K (k,none)) c (facePoint M i) (column (D.transfer M η) i) f ∧
        Packet (Q.K (k,some i)) c (facePoint M i) (-(column (D.transfer M η) i)) g ∧
        ∀ x, (∑ n, divStress (y n) x) = f x + g x := by
  obtain ⟨C,hC,hs⟩ := sweep_exists hd i hp.smooth hp.inside hp.mass hp.center Q.path.radius
    (by linarith [Q.size,P.short]) Q.radius le_rfl P.bound
  obtain ⟨δ,hδ,hu⟩ := hs 1 zero_lt_one
  have hb : |(1:ℝ)| ≤ B := by simpa only [abs_one] using P.bound
  let o := fun n => Q.o ((k,i),n)
  choose σ F G u hy using fun n => hu (o n) _ _ (D.axis i) (D.axis i) 1 1 hm hm hb hb
    (by simpa using hδ.le) (by simpa using hδ.le)
  let t := (M:ℝ)^(d-1) * D.weight i
  have hlo (n) : slab i (o n) Q.v B (-6) (-3) ⊆ Q.K (k,none) :=
    Q.path.lower ((k,i),n)
  have hhi (n) : slab i (o n) Q.v B 3 6 ⊆ Q.K (k,some i) :=
    Q.path.upper ((k,i),n)
  obtain ⟨A,f,g,_,hf,hg,he⟩ := spoke_packet hC hy hlo hhi (Q.mass (k,i)) (Q.moment (k,i)) t
  let a := fun n => t*Q.r (k,i) n
  let H := max C (B/(Q.v/16)^(d-1))
  have hall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ n, |η| *(|a n| *H) ≤ 1 :=
    eventually_all.mpr fun n => scaled_small _ zero_lt_one
  filter_upwards [hall,scaled_small A hc] with η hη hA
  refine ⟨fun n x => η • a n • σ n x,fun x => η • f x,fun x => η • g x,?_,?_,?_,?_⟩
  · exact fun n => (((Window.carries (hy n) Q.path.radius le_rfl hb hb).scale
      (a n)).scale η).mono (hη n)
  · rw [D.transfer_axis]
    exact (hf.scale η).mono hA
  · rw [D.transfer_axis,← smul_neg]
    exact (hg.scale η).mono hA
  · intro x
    rw [← smul_add,← he,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [divStress_smul ((hy n).stress.const_smul _),divStress_smul (hy n).stress]

end Placement
end Milton.P9
