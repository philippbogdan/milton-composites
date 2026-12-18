import Milton.P8.RigidAnswer
import Milton.P9.PlanarTrial

/-! The planar question for arbitrary positive definite stiffness
or compliance, using only the single-strain planar layout. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic

variable {D : Tensor 2}

theorem planar_void_short_joint (hD : pd D) : ShortJoint .void D := by
  intro f A ha hA e he
  have hne : e ≠ 0 := fun hz => by simp [hz] at he
  apply (short_compressed ha hne).joint localTests (Or.inl rfl) hD ha hA
  intro ε hε
  obtain ⟨c,K,h⟩ := P9.porousFrames_plane e he ε hε
  exact ⟨_,_,h.data he⟩

theorem planar_answer (p : Phase) (hD : pd D) :
    endpoints p D ∧ ∀ f : ℝ, 0 < f → f < 1 → tensorTest p D f := by
  cases p with
  | rigid => exact rigid_answer (Or.inl rfl) hD
  | void =>
    exact ⟨endpoints_of_pd .void hD,fun _ hf hf1 =>
      tensorTest_of_release localTests (planar_void_short_joint hD) (Or.inl rfl) hD hf hf1⟩

theorem planar_joint_test (p : Phase) (hD : pd D) {f : ℝ}
    (hf : 0 < f) (hf1 : f < 1) (T : Tensor 2) :
    T ∈ joint p D f ↔ test p D f T := by
  cases p with
  | rigid => exact rigid_joint_test (Or.inl rfl) hD hf hf1 T
  | void =>
    exact joint_iff_test_of_release localTests (planar_void_short_joint hD)
      (Or.inl rfl) hD hf hf1 T

end Milton.P8
