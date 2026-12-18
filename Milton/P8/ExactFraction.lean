import Milton.P8.FixedTrial
import Milton.P8.Necessity
import Milton.Targets.P8

/-!
Recover the test at exactly the given fraction on any prescribed lattice
from its positive strict part in the joint closure. All limits are taken
on common finite probe lists, then in the tensor norm.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace

variable {d n : ℕ} {p : Phase} {D T : Tensor d} {f : ℝ}

/-- The only joint sufficiency input needed for the fixed-lattice limit. -/
def StrictJoint (p : Phase) (D : Tensor d) : Prop :=
  ∀ {g : ℝ}, 0 < g → g < 1 → ∀ {A}, pd A → strictBound p D g A → A ∈ joint p D g

theorem fixedCost_tendsto {u r : ℕ → ℝ} (hf1 : f < 1)
    (hu : Tendsto u atTop (𝓝 f)) (hr : Tendsto r atTop (𝓝 0)) (x a : ℝ) :
    Tendsto (fun i => fixedCost f (u i) (r i) x a) atTop (𝓝 a) := by
  have ht := sub_pos.mpr hf1
  have hs : Tendsto (fun i => fixedShare f (u i)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 1-f)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hu) ht.ne'
    rwa [div_self ht.ne'] at h
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub hs).mul_const x).add
    (hs.mul ((tendsto_const_nhds (x := a)).add hr))
  simpa only [fixedCost, sub_self, zero_mul, add_zero, one_mul, zero_add] using h

theorem fixed_trial_limit (hf1 : f < 1) (ht : pd T)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (V d))
    {L : Lattice d} {c : ℕ → Cell d} {B : ℕ → Tensor d} {u r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, FixedTrial p D T f (r i) L (probe b) (c i) (B i) (u i)) :
    Tendsto B atTop (𝓝 T) := by
  have hl : Tendsto (fun k => f - 2 * r k) atTop (𝓝 f) := by
    simpa using (tendsto_const_nhds (x := f)).sub (hr.const_mul 2)
  have hu : Tendsto u atTop (𝓝 f) := tendsto_of_tendsto_of_tendsto_of_le_of_le hl (tendsto_const_nhds (x := f))
    (fun k => (h k).template.1) (fun k => (h k).template.2.le)
  apply tendsto_of_probe b ht.1 (fun k => (h k).actual.1)
  intro i
  let q := quad T (probe b i)
  have h1 := (tendsto_const_nhds (x := 2*q)).sub
    (fixedCost_tendsto hf1 hu hr (quad D.inverse (T (probe b i))) q)
  rw [show (2:ℝ)*q-q = q by ring] at h1
  have h2 := fixedCost_tendsto hf1 hu hr (quad D (probe b i)) q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun k => (h k).dual i) (fun k => (h k).primal i)

theorem strict_fixedClosure (hloc : LocalTests) (hj : StrictJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1)
    (ht : pd T) (hT : strictBound p D f T) (L : Lattice d) :
    T ∈ fixedClosure p D f L := by
  let r := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b := stdOrthonormalBasis ℝ (V d)
  choose c B u h using fun k => fixed_trial_of_strict hloc hd hD ht hf hf1 hT
    (fun _ h0 h1 => hj h0 h1 ht) L (probe b) (hr k)
  have hB := fixed_trial_limit hf1 ht b hr0 h
  exact mem_closure_of_tendsto hB (Eventually.of_forall fun k =>
    ⟨c k,(h k).lattice,(h k).fraction,(h k).actual⟩)

theorem test_fixedClosure (hloc : LocalTests) (hj : StrictJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1)
    (hT : test p D f T) (L : Lattice d) : T ∈ fixedClosure p D f L := by
  refine closure_minimal ?_ (show IsClosed (fixedClosure p D f L) from isClosed_closure)
    (strict_approx hd hf hf1 hT)
  rintro A ⟨ha,hA⟩
  exact strict_fixedClosure hloc hj hd hD hf hf1 ha hA L

theorem tensorTest_of_strict_joint (hloc : LocalTests) (hj : StrictJoint p D)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    tensorTest p D f := by
  refine ⟨fun T => ⟨exactClosure_test hd hD hf hf1, ?_⟩, ?_⟩
  · let L : Lattice d := ContinuousLinearEquiv.refl ℝ _
    exact fun h => fixedClosure_subset p D f L (test_fixedClosure hloc hj hd hD hf hf1 h L)
  · intro L
    apply Subset.antisymm (fixedClosure_subset p D f L)
    intro T h
    exact test_fixedClosure hloc hj hd hD hf hf1 (exactClosure_test hd hD hf hf1 h) L

end Milton.P8
