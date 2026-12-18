import Milton.P9.CorridorPorts

/-!
Protected primary branches and their attachment to disjoint compact
networks. The short leg lies inside the doubled casing. Only the
middle collar is needed for the balance corrections.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set
open scoped Classical

variable {d M : ℕ} {κ γ : Type} {U : Set (X d)}
variable {t s : Fin d → Fin d} {u : γ → ℝ} {w ρ B : ℝ}
variable {A : Lane d M γ → κ} {x : X d}

structure Columns (t s : Fin d → Fin d) (u : γ → ℝ) (w ρ B : ℝ) (M : ℕ) (U : Set (X d)) : Prop where
  room : Chamber t s u w ρ M U
  positive : 0 < w
  small : w < 1/64
  size : 4 ≤ M
  width : 1 ≤ B
  radius : ρ = (6*B+1)*w

def joined (t s : Fin d → Fin d) (u : γ → ℝ) (w ρ B : ℝ) (A : Lane d M γ → κ)
    (L : κ → Set (X d)) (k : κ) :=
  L k ∪ ⋃ j : Named A k, attached t s u w ρ B j.val

namespace Columns
variable (c : Columns t s u w ρ B M U)
include c

theorem pos : 0 < ρ := by rw [c.radius]; exact mul_pos (by linarith [c.width]) c.positive

theorem axial (j : Lane d M γ) : anchor t u j j.1 = M :=
  (c.room.leg j _ (left_mem_segment _ _ _)).2

theorem double (j : Lane d M γ) :
    caseBox t u w ρ j ⊆ caseBox t u w (2*ρ) j :=
  fun _ hx => ⟨hx.1,fun k hk => (hx.2 k hk).trans (by linarith [c.pos])⟩

theorem middle_small (j : Lane d M γ) (hx : x ∈ middle t u w B j) :
    x ∈ caseBox t u w ρ j ∧ |x j.1 - anchor t u j j.1| ≤ w/8 := by
  have hm : |x j.1 - anchor t u j j.1| ≤ w/8 := by
    rw [abs_le]
    constructor <;> linarith [hx.1.1,hx.1.2]
  refine ⟨⟨hm.trans (by linarith [c.positive]),?_⟩,hm⟩
  intro a ha
  rw [c.radius]
  exact hx.2 a ha

theorem bounds (j : Lane d M γ) (hx : x ∈ attached t s u w ρ B j) :
    x ∈ caseBox t u w (2*ρ) j ∧ |x j.1 - anchor t u j j.1| ≤ w/8 := by
  rcases hx with hx|hx
  · have he := c.room.leg j _ hx
    exact ⟨he.1,by rw [he.2,c.axial,sub_self,abs_zero]; linarith [c.positive]⟩
  · exact ⟨c.double j (c.middle_small j hx).1,(c.middle_small j hx).2⟩

theorem in_gap (j : Lane d M γ) : attached t s u w ρ B j ⊆ gap d M w := by
  intro x hx
  obtain ⟨ha,hb⟩ := c.bounds j hx
  rw [c.axial] at hb
  refine ⟨?_,j.1,hb.trans_lt (by linarith [c.positive])⟩
  intro k
  by_cases hk : k = j.1
  · rw [hk]
    have hM : (4:ℝ) ≤ M := by exact_mod_cast c.size
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    constructor <;> linarith [c.positive,c.small]
  · have he := c.room.fit j x ha k hk
    have ht := tile_bounds (index_lt j k hk) (x := x k) (by
      simpa only [tileCenter,dite_eq_right hk,index] using he)
    constructor <;> linarith [ht.1,ht.2,c.positive,c.small]

theorem attached_compact (j : Lane d M γ) : IsCompact (attached t s u w ρ B j) := by
  have hs : IsCompact (legPiece t s u ρ j) := by
    rw [legPiece,segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hm : middle t u w B j ⊆ gapBox d M w :=
    fun _ hx => gap_subset (c.in_gap j (Or.inr hx))
  exact hs.union (isCompact_Icc.of_isClosed_subset (slab_closed _ _ _ _ _ _) hm)

theorem attached_connected (j : Lane d M γ) : IsConnected (attached t s u w ρ B j) := by
  have h₁ : anchor t u j ∈ legPiece t s u ρ j := left_mem_segment _ _ _
  have h₂ : anchor t u j ∈ middle t u w B j := by
    simp only [middle,slab,mem_ofPred_eq,sub_self,abs_zero,mem_Icc]
    exact ⟨⟨by linarith [c.positive],by linarith [c.positive]⟩,fun _ _ => c.radius ▸ c.pos.le⟩
  exact ((convex_segment _ _).isConnected ⟨_,h₁⟩).union ⟨_,h₁,h₂⟩
    ((slab_convex _ _ _ _ _ _).isConnected ⟨_,h₂⟩)

theorem disjoint_starts (k l : κ) (hne : k ≠ l) :
    Disjoint (starts t s u ρ A k) (guards t s u ρ A l) := by
  apply disjoint_left.mpr
  rintro _ ⟨j,rfl⟩ hx
  obtain ⟨j',h'⟩ := mem_iUnion.mp hx
  have hne' : j.val ≠ j'.val := fun h => hne (j.property.symm.trans
    ((congrArg A h).trans j'.property))
  exact disjoint_left.mp (c.room.separate hne')
    (c.room.leg j.val _ (right_mem_segment _ _ _)).1 (c.room.leg j'.val _ h').1

variable {L : κ → Set (X d)}

theorem join_good [Fintype γ] (k : κ)
    (hL : IsCompact (L k) ∧ IsConnected (L k) ∧ starts t s u ρ A k ⊆ L k ∧ L k ⊆ U) :
    IsCompact (joined t s u w ρ B A L k) ∧ IsConnected (joined t s u w ρ B A L k) ∧
      joined t s u w ρ B A L k ⊆ gap d M w := by
  refine ⟨hL.1.union (isCompact_iUnion fun j => c.attached_compact j.val),?_,?_⟩
  · refine connected_attach hL.2.1 (fun j => c.attached_connected j.val) ?_
    intro j
    exact ⟨_,hL.2.2.1 ⟨j,rfl⟩,Or.inl (right_mem_segment _ _ _)⟩
  · exact union_subset (hL.2.2.2.trans c.room.inside) (iUnion_subset fun j => c.in_gap j.val)

theorem join_clear (k l : κ) (hU : L k ⊆ U)
    (hS : Disjoint (L k) (guards t s u ρ A l)) :
    Disjoint (L k) (⋃ j : Named A l, attached t s u w ρ B j.val) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  rcases hj with hj|hj
  · exact disjoint_left.mp hS hx (mem_iUnion.mpr ⟨j,hj⟩)
  · exact disjoint_left.mp (c.room.free j.val) (hU hx) (c.middle_small _ hj).1

theorem join_disjoint (hU : ∀ k, L k ⊆ U)
    (hd : Pairwise fun k l => Disjoint (L k) (L l))
    (hS : ∀ k l, k ≠ l → Disjoint (L k) (guards t s u ρ A l)) :
    Pairwise fun k l => Disjoint (joined t s u w ρ B A L k) (joined t s u w ρ B A L l) := by
  intro k l hne
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨hd hne,c.join_clear k l (hU k) (hS k l hne)⟩,
    disjoint_union_right.mpr ⟨(c.join_clear l k (hU l) (hS l k hne.symm)).symm,?_⟩⟩
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨j',hj'⟩ := mem_iUnion.mp hy
  have hne' : j.val ≠ j'.val := fun h => hne (j.property.symm.trans
    ((congrArg A h).trans j'.property))
  exact disjoint_left.mp (c.room.separate hne') (c.bounds _ hj).1 (c.bounds _ hj').1

end Columns
end Milton.P9.Collar
