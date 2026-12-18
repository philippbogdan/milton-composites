import Milton.P9.MainPair
import Milton.P9.BlockLink
import Milton.P9.PacketSum

/-!
# From paired loads to a layer of the central stress

There are two layers per generator. Their sum fixes the prescribed
core stress. The common bound for both central blocks is fixed
before choosing the side length of the period. Only the admissible
size of the perturbation can depend on that length.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
variable {d M : ℕ} {κ : Type} {B w η C A ε δ c : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d} {s : κ → V d}
  {p : ℝ → ℝ}

def Supplies (D : Design R S) (a : Bool) (L : Lattice d) (M : ℕ) (w C A η : ℝ) : Prop :=
  ∀ F G : FacePressure d M,
    (∀ i k, TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M C (F i k)) →
    (∀ i k, TileLoad i k (3*w) (6*w) 0 C (G i k)) →
    ∃ σ, Link L M w (D.upper a) σ (demand (D.upper a) (D.upper a - η • D.delta a) F G) ∧
      ∀ x, ‖σ x‖ ≤ A

theorem supplies_all [Fintype κ] (hd : 3 ≤ d) (hw : 0 < w) (hw' : w < 1/64)
    (hC : 0 < C) (D : ∀ k, Design R (s k)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ M : ℕ, 4 ≤ M → ∀ L : Lattice d,
      (∀ x, L x = (M:ℝ) • x) → volume.real (openPeriod L) = (M:ℝ)^d →
        ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k a, Supplies (D k) a L M w C A η := by
  choose T _ ht using fun j : κ × Bool => block_link hd ((D j.1).upper j.2)
    ((D j.1).delta j.2) ((D j.1).balanced j.2) hw hw' C hC
  obtain ⟨A,hA,ha⟩ := finite_major T
  refine ⟨A,hA,fun M hM L hL hv => eventually_all.mpr fun k => eventually_all.mpr fun a => ?_⟩
  obtain ⟨e,he,hs⟩ := ht (k,a) M hM L hL hv
  filter_upwards [eventually_small he,self_mem_nhdsWithin] with η ht' hη
  intro F G hF hG
  obtain ⟨σ,hσ,hb⟩ := hs η hη ht' F G hF hG
  exact ⟨σ,hσ,fun x => (hb x).trans (ha (k,a)).le⟩

abbrev PrimaryRow (d M : ℕ) := Σ i : Fin d, FaceTile M i × Bool

namespace Placement

theorem layer (Q : Placement P M L) (hC : 0 < C) (hε : 0 < ε)
    (hs : Sweeps d p w P.bar_radius B C ε δ)
    (k : κ) (D : Design R S) (h : Orientation D B η) (ha : Aligned D η δ)
    (a : Bool) (hu : Supplies D a L M w C A η)
    (hc : 2*(M:ℝ)^(d-1)*ε ≤ c) :
    ∃ (σ : Field d) (F : X d → X d) (y : PrimaryRow d M → Field d)
      (g : Fin d → X d → X d),
      Link L M w (D.upper a) σ F ∧ (∀ x, ‖σ x‖ ≤ A) ∧
      (∀ j, (P.main k D h (a,j)).Carries B p (max C (B/(w/16)^(d-1))) (y j)) ∧
      (∀ i, Packet (Q.K (k,some i)) c (facePoint M i)
        ((M:ℝ)^(d-1) • η • column (D.delta a) i) (g i)) ∧
      ∀ x, (∑ j, divStress (y j) x) = F x + ∑ i, g i x := by
  choose y F G g hy hF hG hg he using Q.primary hC hε hs k D h ha a
  obtain ⟨σ,hσ,hb⟩ := hu F G hF hG
  refine ⟨σ,_,fun j => y j.1 j.2.1 j.2.2,g,hσ,hb,
    fun j => hy j.1 j.2.1 j.2.2,?_,?_⟩
  · intro i
    have hp := (hg i).mono hc
    rw [D.lo_eq,sub_sub_cancel] at hp
    exact hp
  · intro x
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,he,Finset.sum_add_distrib]
    rfl

end Placement
end Milton.P9
