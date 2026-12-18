import Milton.P8.Normalize
import Milton.P8.RigidForce
import Milton.P8.RigidUniform
import Milton.P8.RigidChords

/-!
Physical coordinates for both directions of the contact construction.
The factor 1/N for velocities cancels the factor N for lengths in
the Lipschitz bound. All null frontiers remain null in the normalized
cell measure.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped NNReal

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {D : Network L E b}
variable {H : V d} {F U : Set (X d)} {w u : X d → X d} {C : ℝ}

def physical (L : Lattice d) (hN : 0 < (N:ℝ)) := scaleLattice L (inv_pos.mpr hN)

theorem physical_apply (L : Lattice d) (hN : 0 < (N:ℝ)) (x : X d) :
    physical L hN x = (N:ℝ)⁻¹ • L x := rfl

theorem physical_symm (L : Lattice d) (hN : 0 < (N:ℝ)) (x : X d) :
    (physical L hN).symm x = (N:ℝ) • L.symm x := by
  rw [physical,scaleLattice_symm,inv_inv,map_smul]

theorem physical_period (L : Lattice d) (hN : 0 < (N:ℝ)) (z : Fin d → ℤ) :
    physical L hN (periodVec N z) = L (fun i => (z i:ℝ)) := by
  rw [physical_apply,periodVec,map_smul,inv_smul_smul₀ hN.ne']

theorem OnGrid.physical_image (h : OnGrid N (fun x => x ∈ F))
    (L : Lattice d) (hN : 0 < (N:ℝ)) :
    periodic L (fun x => x ∈ physical L hN '' F) := by
  intro z x
  rw [(physical L hN).image_eq_preimage_symm]
  simp only [mem_preimage,map_add,← physical_period L hN z,
    ContinuousLinearEquiv.symm_apply_apply]
  exact h z _

theorem OnGrid.physical_velocity (h : OnGrid N u) (L : Lattice d) (hN : 0 < (N:ℝ)) :
    periodic L (fun x => (N:ℝ)⁻¹ • u ((physical L hN).symm x)) := by
  intro z x
  simp only [map_add,← physical_period L hN z,ContinuousLinearEquiv.symm_apply_apply,h z]

theorem image_regular (L J : Lattice d) (hr : volume (frontier F) = 0) :
    periodMeasure L (frontier (J '' F)) = 0 := by
  apply average_ac L
  have he : J '' frontier F = frontier (J '' F) := J.toHomeomorph.image_frontier F
  rw [← he,Measure.addHaar_image_continuousLinearEquiv,hr,mul_zero]

def Network.cell (D : Network L E b) (hN : 0 < (N:ℝ)) : Cell d where
  lattice := L
  solid := (physical L hN '' D.frame N)ᶜ
  measurable := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    exact ((D.frame_closed N).preimage (physical L hN).symm.continuous).isOpen_compl.measurableSet
      |>.nullMeasurableSet
  repeats := by
    intro z x
    have he := (D.frame_shift N).physical_image L hN z x
    exact congrArg Not he

theorem Network.rigid_region (D : Network L E b) (hN : 0 < (N:ℝ)) :
    (D.cell hN).solidᶜ = physical L hN '' D.frame N := compl_compl _

theorem Network.physical_force (D : Network L E b) (hN : 0 < (N:ℝ))
    (hc : Coherent (trivialBasis d) (D.cell hN).solidᶜ (total H w))
    (hp : periodic L w) : ∀ h, Fits L (E h) (b h) H := by
  rw [D.rigid_region hN] at hc
  have he (x : X d) : L x = (N:ℝ) • trivialBasis d (physical L hN x) := by
    change L x = (N:ℝ) • physical L hN x
    rw [physical_apply,smul_inv_smul₀ hN.ne']
  have hs : D.frame N ⊆ place (physical L hN) 0 ⁻¹' (physical L hN '' D.frame N) := by
    intro x hx
    exact ⟨x,hx,by rw [place_apply,add_zero]⟩
  apply D.force hN (hc.pull he 0 hs)
  intro z x
  simp only [place_apply,add_zero,map_add,total,hp z,
    physical_apply,stretch_add,stretch_smul,periodVec,map_smul,smul_add,
    smul_inv_smul₀ hN.ne']
  abel

theorem physical_rigid (hN : 0 < (N:ℝ))
    (hr : ExactRigid L F (fun x => stretch H (L x) + u x)) :
    ExactRigid (trivialBasis d) (physical L hN '' F)
      (total H (fun x => (N:ℝ)⁻¹ • u ((physical L hN).symm x))) := by
  have he (x : X d) : trivialBasis d x = (N:ℝ)⁻¹ • L ((physical L hN).symm x) :=
    ((physical L hN).apply_symm_apply x).symm
  have h := hr.pull he 0
  have hset : place (physical L hN).symm 0 ⁻¹' F = physical L hN '' F := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    ext x
    simp only [mem_preimage,place_apply,add_zero]
  rw [hset] at h
  apply h.congr
  intro x _
  simp only [total,place_apply,add_zero,smul_add,← stretch_smul,← he]
  rfl

theorem physical_bound (hN : 0 < (N:ℝ)) (L : Lattice d) (hc : 0 ≤ C)
    (hu : ∀ x y, ‖u x - u y‖ ≤ C * ‖x-y‖) (x y : X d) :
    ‖(N:ℝ)⁻¹ • u ((physical L hN).symm x) - (N:ℝ)⁻¹ • u ((physical L hN).symm y)‖ ≤
      C * ‖L.symm.toContinuousLinearMap‖ * ‖x-y‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  apply (mul_le_mul_of_nonneg_left (hu _ _) (inv_pos.mpr hN).le).trans
  rw [← map_sub,physical_symm,norm_smul,Real.norm_eq_abs,abs_of_pos hN]
  rw [mul_left_comm C,← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.symm.toContinuousLinearMap.le_opNorm _) hc

theorem Recovers.physical_field (h : Recovers D N H C) (hN : 0 < (N:ℝ)) (hC : 0 ≤ C) :
    ∃ w : X d → X d, periodic L w ∧
      LipschitzWith ⟨C * ‖L.symm.toContinuousLinearMap‖,by positivity⟩ w ∧
      (∀ x ∉ physical L hN '' zone d k N, w x = 0) ∧
      (∀ᵐ x ∂periodMeasure L, x ∉ (D.cell hN).solid → H + sym (jac w x) = 0) := by
  obtain ⟨u,hp,hl,hz,hr⟩ := h
  refine ⟨_,hp.physical_velocity L hN,
    lipschitzWith_iff_norm_sub_le.mpr (physical_bound hN L hC hl),?_,?_⟩
  · intro x hx
    have hx' : (physical L hN).symm x ∉ zone d k N := by
      rwa [ContinuousLinearEquiv.image_eq_preimage_symm,mem_preimage] at hx
    rw [hz _ hx',smul_zero]
  · have he := physical_rigid hN hr
    rw [← D.rigid_region hN] at he
    exact (exact_strain he).filter_mono (average_ac L).ae_le

end Milton.P8.Rigid
