import Milton.P8.RigidPatching

/-!
Periodic recovery in lattice coordinates. Each active copy agrees
exactly with its local prescription. On almost every point of the
closed framework the total displacement is a rigid motion on an
open neighborhood.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology Metric
open scoped NNReal

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {u v : X d → X d} {H : V d}
variable {D : Network L E b} {F : Set (X d)}

theorem ExactRigid.add (hu : ExactRigid L F u) (hv : ExactRigid L F v) :
    ExactRigid L F (u+v) := by
  filter_upwards [hu,hv] with x hx hy h
  obtain ⟨m,hm⟩ := hx h
  obtain ⟨n,hn⟩ := hy h
  refine ⟨m.add n,?_⟩
  filter_upwards [hm,hn] with y h₁ h₂
  exact ⟨h₁.1,by rw [Pi.add_apply,h₁.2,h₂.2]; exact (Motion.add_eval m n (L y)).symm⟩

theorem ExactRigid.smul (hu : ExactRigid L F u) (a : ℝ) :
    ExactRigid L F (a • u) := by
  filter_upwards [hu] with x hx h
  obtain ⟨m,hm⟩ := hx h
  refine ⟨m.smul a,?_⟩
  filter_upwards [hm] with y h₁
  exact ⟨h₁.1,by rw [Pi.smul_apply,h₁.2]; exact (Motion.smul_eval m a (L y)).symm⟩

theorem ExactRigid.const (hr : volume (frontier F) = 0) (L : Lattice d) (a : X d) :
    ExactRigid L F (fun _ => a) := by
  have ha : ∀ᵐ x ∂volume, x ∉ frontier F := ae_iff.mpr (by simpa using hr)
  filter_upwards [ha] with x hx h
  have hi : x ∈ interior F := by_contra fun h' => hx ⟨subset_closure h,h'⟩
  refine ⟨⟨a,0,fun x => dotProduct_zero _⟩,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
  exact ⟨hy,(add_zero _).symm⟩

theorem ExactRigid.translate (hu : ExactRigid L F u) (a : X d) :
    ExactRigid L ((fun x => x-a) ⁻¹' F) (fun x => u (x-a)) := by
  have h := hu.pull (K := L) (J := ContinuousLinearEquiv.refl ℝ (X d)) (γ := 1)
    (fun _ => (one_smul ℝ _).symm) (-a)
  simp only [one_smul] at h
  simp only [sub_eq_add_neg]
  exact h

theorem Prescription.agree (P : Prescription D H)
    (hg : ∀ x v, P.values N x v → u x = v) :
    ExactRigid L (D.frame N) (fun x => stretch H (L x) + u x) := by
  unfold Network.frame orbit
  apply exactRigid_iUnion
  intro e
  apply exactRigid_iUnion
  intro j
  apply exactRigid_iUnion
  intro z
  let a := start N e.val.1 e.val.2 j.val z
  have h := (P.rigid e).translate a
  have h' := ExactRigid.const (shift_regular a (D.rule e).regular) L (stretch H (L a))
  apply (h'.add h).congr
  intro x hx
  have hx' : u x = P.f e (x-a) := hg _ _ (.inr ⟨e,j,z,hx,rfl⟩)
  simp only [Pi.add_apply,hx',map_sub,stretch_sub]
  abel

def Recovers (D : Network L E b) (N : ℕ) (H : V d) (C : ℝ) : Prop :=
  ∃ u : X d → X d, OnGrid N u ∧
    (∀ x y, ‖u x - u y‖ ≤ C * ‖x-y‖) ∧
    (∀ x ∉ zone d k N, u x = 0) ∧
    ExactRigid L (D.frame N) (fun x => stretch H (L x) + u x)

theorem Network.recovers (D : Network L E b) (hg : GridSeparation d)
    (hk : d = 2 → k = 1) (h : ∀ h, Fits L (E h) (b h) H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 4*k+4 ≤ N → Recovers D N H C := by
  obtain ⟨P⟩ := D.prescription h
  refine ⟨↑(400 * P.K : ℝ≥0),NNReal.coe_nonneg _,?_⟩
  intro N hN
  obtain ⟨u,hp,hl,he⟩ := grid_extension (P.consistent hg hk hN) (P.values_shift N)
  exact ⟨u,hp,hl.norm_sub_le,fun x hx => he x _ (.inl ⟨hx,rfl⟩),P.agree he⟩

end Milton.P8.Rigid
