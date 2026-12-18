import Milton.P8.RigidRecovery

/-!
A fixed orthonormal basis of the allowed strain space reduces the
quantitative recovery estimate to finitely many prescriptions. The
same grid scale can be used for every load.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {D : Network L E b} {G H : V d} {C C' : ℝ}

theorem stretch_sum_load (G H : V d) (x : X d) :
    stretch (G+H) x = stretch G x + stretch H x := by
  ext i
  simp [stretch,add_mul,Finset.sum_add_distrib]

theorem stretch_scaled_load (a : ℝ) (H : V d) (x : X d) :
    stretch (a • H) x = a • stretch H x := by
  ext i
  simp [stretch,mul_assoc,Finset.mul_sum]

theorem stretch_zero_load (x : X d) : stretch 0 x = 0 := by
  ext i
  simp [stretch]

theorem Recovers.zero (D : Network L E b) (N : ℕ) : Recovers D N 0 0 := by
  refine ⟨fun _ => 0,fun _ _ => rfl,by simp,fun _ _ => rfl,?_⟩
  simpa only [stretch_zero_load,add_zero] using ExactRigid.const (D.frame_regular N) L 0

theorem Recovers.mono (h : Recovers D N H C) (hle : C ≤ C') : Recovers D N H C' := by
  obtain ⟨u,hp,hl,he,hr⟩ := h
  exact ⟨u,hp,fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),he,hr⟩

theorem Recovers.add (h : Recovers D N G C) (h' : Recovers D N H C') :
    Recovers D N (G+H) (C+C') := by
  obtain ⟨u,hp,hl,he,hr⟩ := h
  obtain ⟨v,hp',hl',he',hr'⟩ := h'
  refine ⟨u+v,?_,?_,?_,?_⟩
  · intro z x
    simp only [Pi.add_apply,hp z x,hp' z x]
  · intro x y
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hl x y) (hl' x y))
  · intro x hx
    rw [Pi.add_apply,he x hx,he' x hx,add_zero]
  · apply (hr.add hr').congr
    intro x _
    simp only [Pi.add_apply,stretch_sum_load]
    abel

theorem Recovers.smul (a : ℝ) (h : Recovers D N H C) : Recovers D N (a • H) (|a| * C) := by
  obtain ⟨u,hp,hl,he,hr⟩ := h
  refine ⟨a • u,?_,?_,?_,?_⟩
  · intro z x
    simp only [Pi.smul_apply,hp z x]
  · intro x y
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg _)
  · intro x hx
    rw [Pi.smul_apply,he x hx,smul_zero]
  · apply (hr.smul a).congr
    intro x _
    simp only [Pi.smul_apply,stretch_scaled_load,smul_add]

theorem Recovers.sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (G : ι → V d) (C : ι → ℝ)
    (h : ∀ i, Recovers D N (G i) (C i)) :
    Recovers D N (∑ i ∈ s, a i • G i) (∑ i ∈ s, |a i| * C i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Recovers.zero D N
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((h i).smul (a i)).add ih

theorem Network.uniform (D : Network L E b) (hg : GridSeparation d)
    (hk : d = 2 → k = 1) {R : Submodule ℝ (V d)}
    (h : ∀ H ∈ R, ∀ h, Fits L (E h) (b h) H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 4*k+4 ≤ N → ∀ H ∈ R, Recovers D N H (C * ‖H‖) := by
  let B := stdOrthonormalBasis ℝ R
  choose K hK hr using fun i => D.recovers hg hk (h _ (B i).property)
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,?_⟩
  intro N hN H hH
  let v : R := ⟨H,hH⟩
  let a := fun i => B.repr v i
  have ha (i) : |a i| ≤ ‖H‖ := by
    rw [show a i = ⟪B i,v⟫_ℝ from B.repr_apply_apply v i]
    simpa only [B.norm_eq_one,one_mul] using! abs_real_inner_le_norm (B i) v
  have hsum : (∑ i, a i • (B i).val) = H := by
    have he := congrArg R.subtype (B.sum_repr v)
    simpa only [map_sum,map_smul] using! he
  have he := Recovers.sum Finset.univ a (fun i => (B i).val) K (fun i => hr i N hN)
  rw [hsum] at he
  apply he.mono
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (K i)]
    exact mul_le_mul_of_nonneg_right (ha i) (hK i)

end Milton.P8.Rigid
