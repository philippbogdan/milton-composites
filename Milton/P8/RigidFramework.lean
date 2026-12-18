import Milton.Companion.P8.RigidContacts
import Milton.P8.ContactFromFramework
import Milton.P8.RigidTwo
import Milton.P8.RigidThree
import Milton.P8.RigidSeparation
import Milton.P8.RigidVolume
import Milton.P8.RigidEstimate
import Milton.P8.RigidCoherence

/-!
# Rigid contacts in two and three dimensions

A normalized system of axial readings supplies the finite hub data.
Repeat its thin rigid mechanisms on one sufficiently fine grid. The
whole gradient estimate and all contact readings hold simultaneously
for that grid. The closed neighborhood needed for dual insertion is
obtained by passing to the closure of the open neighborhood.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic Rigid Set MeasureTheory

theorem lemma86 : Lemma86 := by
  intro d hd R hb ht ε hε
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have hR : Readings R := by
    rcases hd with rfl | rfl
    · exact readings_two R hb ht
    · exact readings_three R hb ht
  obtain ⟨k,L,E,b,hvol,hk,hb',hfit⟩ := hR.normalized
  obtain ⟨D⟩ := network_exists hd L hb'
  obtain ⟨C,hC,hrec⟩ := D.uniform (grid_separation d hd) hk (R := R) (fun H => (hfit H).mp)
  obtain ⟨δ,hδ,hδε,hδC⟩ := energy_choice ε ((d:ℝ) * C * ‖L.symm.toContinuousLinearMap‖) hε
  obtain ⟨N,hN,hNk,hsmall⟩ := small_hubs hd L k δ hδ
  let U := physical L hN '' zone d k N
  change (periodMeasure L).real U < δ at hsmall
  have ho : IsOpen U := (physical L hN).isOpenMap _ (zone_open d k N)
  have hr : periodMeasure L (frontier U) = 0 := image_regular _ _ (zone_regular d k N)
  refine ⟨D.cell hN,U,hvol,?_,?_,ho,(zone_shift d k N).physical_image L hN,?_,
    hsmall.trans_le hδε,hr,?_,?_⟩
  · rw [D.rigid_region hN,ContinuousLinearEquiv.image_eq_preimage_symm]
    exact (D.frame_closed N).preimage (physical L hN).symm.continuous
  · rw [D.rigid_region hN]
    exact image_regular L _ (D.frame_regular N)
  · rw [D.rigid_region hN]
    exact image_mono (D.frame_zone N)
  · intro H w G hw hz
    exact (hfit H).mpr (D.physical_force hN (coherent hd hw hz) hw.1)
  · intro H hH
    exact (hrec N hNk H hH).estimate hN hC
      ((mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)).trans hδC) ho hr

theorem rigidContact : RigidContact := rigidContact_of_lemma86 lemma86

theorem rigidReleaseContact : RigidReleaseContact := rigidContact.release

end Milton.P8
