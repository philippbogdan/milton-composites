import Milton.P8.RigidLimit
import Milton.P8.ContactFromFramework
import Milton.Common.SmoothApprox

/-!
Analytic rigidity for the rigid-phase realization. Periodic convolution
regularizes the strain and vanishes on prescribed compact subsets of
the open rigid region. No trace is prescribed on the phase boundary.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {c : Cell d} {w : X d → X d} {G : X d → Array₂ d} {H : V d}

theorem coherent (hd : dimOK d) (hw : weakGradient c w G)
    (hz : ∀ᵐ x ∂c.avg, x ∉ c.solid → H + sym (G x) = 0) :
    Coherent (trivialBasis d) c.solidᶜ (total H w) := by
  let z : Field d := fun x => H + sym (G x)
  have hs : strain c H z := by
    refine ⟨?_,w,G,hw,Eventually.of_forall fun _ => rfl⟩
    have he := atMean_add (atMean_const c H) (strain_of_gradient hw).1
    rw [add_zero] at he
    exact he
  obtain ⟨k,hk⟩ := smoothing_exists c.lattice
  choose v hv hp he using fun n => hk.field_strain hs n
  apply coherent_of_smooth_limit hd hw hv hp
  · have ha := hk.field_approx hs.1
    simp only [he,z,add_sub_add_left_eq_sub] at ha
    exact ha
  · intro K hK hsub
    have hper : periodic c.lattice (fun x => x ∈ c.solidᶜ) := by
      intro n x
      simp only [mem_compl_iff, c.repeats n x]
    have hzero : ∀ᵐ x ∂c.avg, x ∈ interior c.solidᶜ → z x = 0 := by
      filter_upwards [hz] with x hx h using hx (interior_subset h)
    filter_upwards [hk.field_zero hs.1 hK isOpen_interior hsub (per_interior hper) hzero]
      with n hn x hx
    rw [← he]
    exact hn x hx

end Milton.P8.Rigid
