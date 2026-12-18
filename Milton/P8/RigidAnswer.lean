import Milton.P8.AfterRigid

/-! Rigid inclusions in the two physical dimensions require only the
rigid contact construction. This branch is independent of every
porous frame and works for each positive definite compliance. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic

variable {d : ℕ} {D : Tensor d}

theorem rigid_short_joint (hd : dimOK d) (hD : pd D) : ShortJoint .rigid D := by
  intro f A ha hA e he
  have hne : e ≠ 0 := fun hz => by simp [hz] at he
  apply (short_compressed ha hne).joint localTests hd hD ha hA
  intro ε hε
  obtain ⟨c,U,h⟩ := rigidReleaseContact d hd e he ε hε
  exact ⟨_,_,h.data hε⟩

theorem rigid_answer (hd : dimOK d) (hD : pd D) :
    endpoints .rigid D ∧ ∀ f : ℝ, 0 < f → f < 1 → tensorTest .rigid D f :=
  ⟨endpoints_of_pd .rigid hD,fun _ hf hf1 =>
    tensorTest_of_release localTests (rigid_short_joint hd hD) hd hD hf hf1⟩

theorem rigid_joint_test (hd : dimOK d) (hD : pd D) {f : ℝ}
    (hf : 0 < f) (hf1 : f < 1) (T : Tensor d) :
    T ∈ joint .rigid D f ↔ test .rigid D f T :=
  joint_iff_test_of_release localTests (rigid_short_joint hd hD) hd hD hf hf1 T

end Milton.P8
