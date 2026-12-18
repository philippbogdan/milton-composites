import Milton.P9.CorrBalance
import Milton.P9.LayerStress

/-!
# A generator stress on the shared arrangement

The central field is the sum of the two layers. Every bar receives its
own local field and all other generators have zero stress there. The
balanced correction on the corridors cancels exactly the loads left
over after matching the two neighboring copies of the central block.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 Set Filter Topology
variable {d M : ℕ} {κ : Type} {B w A C J η ε δ b c : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d} {s : κ → V d}
  {p : ℝ → ℝ}
  (Q : Placement P M L)

def Connects (p : ℝ → ℝ) (c η : ℝ) (k : κ) (D : Design R S) : Prop :=
  ∀ i, ∃ (z : Option (Fin d) → Field d) (f t : X d → X d),
    (∀ n, (Q.spoke k D (i,n)).Carries B p 1 (z n)) ∧
    Packet (Q.K (k,none)) c (facePoint M i) (column (D.transfer M η) i) f ∧
    Packet (Q.K (k,some i)) c (facePoint M i) (-(column (D.transfer M η) i)) t ∧
    ∀ x, (∑ n, divStress (z n) x) = f x + t x

theorem connectors [Fintype κ] (hd : 2 ≤ d) (hp : ProfileData p) (hc : 0 < c)
    (D : ∀ k, Design R (s k)) (hs : ∀ k i, ‖(D k).spoke i‖ ≤ B) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k, Q.Connects p c η k (D k) :=
  eventually_all.mpr fun k => eventually_all.mpr fun i =>
    Q.connector hd hp hc k (D k) i (hs k i)

def sections (y : Bool → PrimaryRow d M → Field d)
    (z : Fin d → Option (Fin d) → Field d) : Slot d M → Field d :=
  Sum.elim (fun j => y j.1 j.2) (fun j => z j.1 j.2)

theorem section_sum (y : Bool → PrimaryRow d M → Field d)
    (z : Fin d → Option (Fin d) → Field d) (x : X d) :
    (∑ j, divStress (sections y z j) x) =
      (∑ j, divStress (y true j) x) + (∑ j, divStress (y false j) x) +
      ∑ i, ∑ n, divStress (z i n) x := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem network (hC : 0 < C) (hε : 0 < ε) (hs : Sweeps d p w P.bar_radius B C ε δ)
    (hb : c+c+c ≤ b) (hv : (d:ℝ)*c ≤ b) (hc : 2*(M:ℝ)^(d-1)*ε ≤ c)
    (ha : ∀ l, Adjusts (Q.K l) (Q.T l) b)
    (h₁ : A+A ≤ J) (h₂ : max C (B/(w/16)^(d-1)) ≤ J) (h₃ : (d:ℝ)+1 ≤ J)
    (k : κ) (D : Design R S) (h : Orientation D B η) (hal : Aligned D η δ)
    (hu : ∀ a, Supplies D a L M w C A η) (hz : Q.Connects p c η k D) :
    ∃ σ F y u, NetworkStress L M w B Q.extra (Q.window k D h) p J S σ F y u := by
  choose σ F y g hl ht hy hg he using fun a => Q.layer hC hε hs k D h hal a (hu a) hc
  choose z f t hcar hf hq hz' using hz
  obtain ⟨u,hsu,hsb,hbu,hdu⟩ := Q.adjust hb hv ha k D η g f t hg hf hq
  have hlink := (hl false).add (hl true)
  rw [D.total] at hlink
  refine ⟨_,_,sections y z,u,hlink,?_,?_,hsu,hsb,fun x => (hbu x).trans h₃,?_⟩
  · exact fun x => (norm_add_le _ _).trans ((add_le_add (ht false x) (ht true x)).trans h₁)
  · rintro (j|j)
    · exact (hy j.1 j.2).mono h₂
    · exact (hcar j.1 j.2).mono ((le_add_of_nonneg_left (Nat.cast_nonneg d)).trans h₃)
  · intro x
    rw [section_sum,he,he,hdu]
    simp only [hz',Finset.sum_add_distrib]
    abel

end Milton.P9.Placement
