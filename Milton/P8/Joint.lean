import Milton.P8.ShortPath
import Milton.P8.Layers
import Milton.P8.ExactFraction
import Milton.P8.CompactConvex

/-!
From the physical layer and release constructions to both tensor tests.
Positive strict tensors follow by rank-one descent below an ideal upper
tensor. Boundary tensors use a limit only after strict realizability.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set

variable {d : ℕ} {p : Phase} {D A T : Tensor d} {f : ℝ}

theorem strict_joint (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) : StrictJoint p D := by
  intro g hg hg1 T ht h
  obtain ⟨_,R,M,hR,hM,hs⟩ := h
  have hA := upper_joint hloc hd hD hR hM hg hg1
  have ha := psd_add_pd (pd_psd ht) hs
  rw [add_sub_cancel] at ha
  exact joint_of_psd_sub hloc hrel hd hD ha hA ht (pd_psd hs)

theorem joint_iff_test_of_release (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) (T : Tensor d) :
    T ∈ joint p D f ↔ test p D f T := by
  refine ⟨joint_test hd hD hf hf1, fun h => ?_⟩
  refine closure_minimal ?_ (isClosed_joint p D f) (strict_approx hd hf hf1 h)
  rintro A ⟨ha,hs⟩
  exact strict_joint hloc hrel hd hD hf hf1 ha hs

theorem joint_iff_bound_of_release (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) (T : Tensor d) :
    T ∈ joint p D f ↔ bound p D f T :=
  (joint_iff_test_of_release hloc hrel hd hD hf hf1 T).trans
    (test_iff_bound p D hf hf1 T)

theorem tensorTest_of_release (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    tensorTest p D f :=
  tensorTest_of_strict_joint hloc (strict_joint hloc hrel hd hD) hd hD hf hf1

theorem layerConclusion_of_release (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    layerConclusion p D f := by
  intro R M hR hm
  have hj := upper_joint hloc hd hD hR hm hf hf1
  refine ⟨upper_layers hD hR hm hf hf1,hj,?_⟩
  exact test_fixedClosure hloc (strict_joint hloc hrel hd hD) hd hD hf hf1
    (joint_test hd hD hf hf1 hj)

theorem answer_of_lemma87 (hloc : LocalTests) (hrel : Lemma87) : Answer := by
  intro d hd κ μ hκ hμ C hC p D
  have hD : pd D := material_pd p (hC.pd hκ hμ)
  exact ⟨endpoints_of_pd p hD, fun _ hf hf1 =>
    tensorTest_of_release hloc (shortJoint_of_lemma87 hrel hd p hD) hd hD hf hf1⟩

theorem theorem81_of_strict (hloc : LocalTests) (hrel : Lemma87)
    (hs : ∀ {d : ℕ}, dimOK d → ∀ {D : Tensor d}, pd D → ∀ (p : Phase) {f : ℝ},
      0 < f → f < 1 → strictConclusion p D f) : Theorem81 := by
  intro d hd C hC p D
  have hD : pd D := material_pd p hC
  have hr : ShortJoint p D := shortJoint_of_lemma87 hrel hd p hD
  refine ⟨endpoints_of_pd p hD,?_⟩
  intro f hf hf1
  have ht := tensorTest_of_release hloc hr hd hD hf hf1
  exact ⟨ht,test_iff_bound p D hf hf1,exactClosure_compact p hD f,
    exactClosure_convex ht.1,layerConclusion_of_release hloc hr hd hD hf hf1,
    hs hd hD p hf hf1⟩

end Milton.P8
