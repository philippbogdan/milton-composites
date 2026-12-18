import Milton.P8.RigidBars
import Milton.P8.RigidSpaces

/-! Spatial readings on one lattice for all hubs. -/
noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Milton.P8.Rigid.Algebra

theorem readings_three (R : Submodule ℝ (V 3)) (_hb : R ≠ ⊥) (ht : R ≠ ⊤) :
    Readings R := by
  obtain ⟨L,k,E,hE,h⟩ := simultaneous_space R ht
  choose b hb he using fun i => space_hub L (E i) (hE i)
  refine ⟨k,L,fun _ => Finset.univ,b,fun h => (by omega),fun i j _ => hb i j,fun H => ?_⟩
  rw [h]
  exact forall_congr' fun i => (he i H).symm

end Milton.P8.Rigid
