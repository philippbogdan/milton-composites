import Milton.P9.Configuration
import Milton.P9.LayoutMotion

/-!
# Matching the displacements at all joints

One hub per generator has a translation and each of its faces has a
translation. The primary bars connect a face to two neighboring bulk
blocks. The spoke pair connects a hub to a face and has zero jump
on its second bar. Multiplication by the period gives the actual
translations in the chart.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 Set Pitch
open scoped InnerProductSpace
variable {d M : ℕ} {κ : Type} {B w η : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {s : κ → V d}
  (Q : Placement P M L) (D : ∀ k, Design R (s k)) (h : ∀ k, Orientation (D k) B η)

theorem step_translation (E : V d) (i : Fin d) :
    linearPart E (step M i) = (M:ℝ) • column E i := by
  change Motion.gradientMap E ((M:ℝ) • Pi.single i 1) = _
  rw [map_smul]
  exact congrArg ((M:ℝ) • ·) (funext fun j => Motion.gradientMap_basis E j i)

theorem motion [Fintype κ] (hη : 0 < η) :
    RigidBed R L (Q.base D h) (arrayBar (Q.windows D h)) := by
  apply layout_motion Q.closed (Q.windows D h) Q.clear.bulk_compact Q.path.bounded
    Q.path.separate Q.closed_clear (Q.array D h)
  intro E hE
  choose U V₀ hU using fun k => (D k).motion E hE η hη
  let Y := fun l : κ × Option (Fin d) =>
    (M:ℝ) • (match l.2 with | none => V₀ l.1 | some i => U l.1 i)
  let f := fun j : κ × Slot d M => Sum.elim (fun _ => (0 : X d))
    (fun _ => (M:ℝ) • V₀ j.1) j.2
  let g := fun j : κ × Slot d M => Sum.elim
    (fun a : MainSlot d M => (M:ℝ) • U j.1 a.2.1)
    (fun a : SpokeSlot d => (M:ℝ) • U j.1 a.1) j.2
  let u := fun j : κ × Slot d M => Sum.elim
    (fun a : MainSlot d M => (M:ℝ) • column E a.2.1)
    (fun a : SpokeSlot d => (M:ℝ) • U j.1 a.1) j.2
  refine ⟨Y,f,g,u,?_,?_,?_⟩
  · rintro ⟨k,j|j⟩
    · have hpair := (hU k j.2.1).2 j.1
      constructor
      · change ((M:ℝ) • U k j.2.1 - 0) ⬝ᵥ Axis.direction j.2.1
          ((D k).lo η j.1 j.2.1) = 0
        rw [sub_zero,smul_dotProduct,Design.lo,Axis.transverse hpair.1,smul_zero]
      · change ((M:ℝ) • column E j.2.1 - (M:ℝ) • U k j.2.1) ⬝ᵥ
          Axis.direction j.2.1 ((D k).hi j.1 j.2.1) = 0
        rw [← smul_sub,smul_dotProduct,Design.hi,Axis.transverse hpair.2,smul_zero]
    · constructor
      · change ((M:ℝ) • U k j.1 - (M:ℝ) • V₀ k) ⬝ᵥ (D k).spoke j.1 = 0
        rw [← smul_sub,smul_dotProduct,(hU k j.1).1,smul_zero]
      · change ((M:ℝ) • U k j.1 - (M:ℝ) • U k j.1) ⬝ᵥ _ = 0
        rw [sub_self,zero_dotProduct]
  · rintro ⟨k,j|j⟩ l x hx hi
    · obtain ⟨rfl,hc⟩ := Q.path.primary (lane k j) l x hx (slab_casing _ _ hi)
      exact Or.inr (Or.inl ⟨hc,rfl⟩)
    · rcases Q.path.ends (station k j) l x hx hi with ⟨rfl,hc⟩|⟨rfl,hc⟩
      · exact Or.inl ⟨hc,rfl⟩
      · exact Or.inr (Or.inr ⟨hc,rfl⟩)
  · rintro ⟨k,j|j⟩ x hx n y z t hi
    · have he : (Q.windows D h (k,Sum.inl j)).o (Q.windows D h (k,Sum.inl j)).i = M :=
        Q.clear.center (lane k j)
      rcases Q.clear.contact (lane k j) x hx n (slab_casing _ _ hi) with ⟨hy,hz⟩|⟨hy,hz⟩
      · left
        constructor
        · unfold t
          rw [he]
          exact hz
        · change (0 : X d) = Motion.gradientMap E y
          rw [show y = 0 from hy,map_zero]
      · right
        constructor
        · unfold t
          rw [he]
          exact hz
        · rw [show y = step M (lane k j).1 from hy,step_translation]
          rfl
    · exact (disjoint_left.mp Q.clear.gap_clear (Q.path.spoke (station k j) hi)
        ((orbit_per L _ n x).mpr (subset_orbit L _ hx))).elim

end Milton.P9.Placement
