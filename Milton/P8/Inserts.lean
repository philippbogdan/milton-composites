import Milton.P8.Convergence
import Milton.P8.DualRecovery
import Milton.P8.LocalTests

/-! Passing from a common list of rim tests to the estimates for a
prescribed finite list of primal and dual means. This reduction keeps
the rim construction explicit as an input. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace

variable {d n m : ℕ} {p : Phase} {c : Cell d}
variable {A B D : Tensor d} {f ε : ℝ}

/-- U is the extreme part of the unit cube. Costs are per unit volume.
There is one U for both lists. -/
structure Insert (p : Phase) (D : Tensor d) (f : ℝ)
    (F : Fin n → V d) (H : Fin m → V d)
    (P : Fin n → ℝ) (Q : Fin m → ℝ) (ε : ℝ) (U : Set (X d)) : Prop where
  inside : U ⊆ openCube d
  measurable : NullMeasurableSet U volume
  regular : volume (frontier U) = 0
  fraction : |cubeFrac U - f| ≤ ε
  upper : ∀ i, ∃ z, localTest p (F i) z ∧ cubeCost U D z ≤ P i + ε
  lower : ∀ j, ∃ y, localTest p.other (H j) y ∧
    (∀ᵐ x ∂volume, x ∈ U → y x = 0) ∧ cubeCost U D.inverse y ≤ Q j + ε

theorem primal_near (hA : response c p D A) (F : V d) (hε : 0 < ε) :
    ∃ z, primal c p F z ∧ energy c D z ≤ quad A F + ε := by
  obtain ⟨_, ⟨z,hz,rfl⟩, _, hi⟩ := (hA.2 F).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨z,hz,hi.le⟩

/-- Finite list from an actual regular cell, including singular A.
The mean of a dual test is parametrized as A·G. -/
theorem regular_insert (hloc : LocalTests) (hd : dimOK d)
    (hD : pd D) (hA : response c p D A) (hchar : dualCharacterization c p)
    (hreg : c.avg (frontier c.solid) = 0)
    (F : Fin n → V d) (G : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D c.frac F (fun j => A (G j))
      (fun i => quad A (F i)) (fun j => quad A (G j)) ε U := by
  have hε₂ := half_pos hε
  choose z hz hez using fun i => primal_near hA (F i) hε₂
  choose y hy hey using fun j => dual_exists_of_characterization hD hA hchar (G j)
  obtain ⟨U,hU,hm,hr,hf,hu,hl⟩ :=
    hloc d hd p D hD c hreg n m F z (fun j => A (G j)) y hz hy _ hε₂
  refine ⟨U,hU,hm,hr,hf.trans (half_le_self hε.le), ?_, ?_⟩
  · intro i
    obtain ⟨z',hz',he'⟩ := hu i
    exact ⟨z',hz',by linarith only [he', hez i]⟩
  · intro j
    obtain ⟨y',hy',hs',he'⟩ := hl j
    rw [hey j] at he'
    exact ⟨y',hy',hs',by linarith only [he', hε]⟩

theorem inverse_quad_apply (ha : pd A) (H : V d) :
    quad A (A.inverse H) = quad A.inverse H := by
  rw [quad, apply_inverse ha, real_inner_comm, quad]

theorem regular_insert_pd (hloc : LocalTests) (hd : dimOK d)
    (hD : pd D) (hA : response c p D A) (ha : pd A) (hchar : dualCharacterization c p)
    (hreg : c.avg (frontier c.solid) = 0)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D c.frac F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  simpa only [apply_inverse ha, inverse_quad_apply ha] using
    regular_insert hloc hd hD hA hchar hreg F (fun j => A.inverse (H j)) hε

/-- A single nearby regular cell approximates the prescribed finite
readings of A and A⁻¹. No conditioning assumption on approximants. -/
theorem joint_near (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ (c : Cell d) (B : Tensor d), c.avg (frontier c.solid) = 0 ∧
      response c p D B ∧ pd B ∧ |c.frac - f| < ε ∧
      (∀ i, quad B (F i) < quad A (F i) + ε) ∧
      (∀ j, quad B.inverse (H j) < quad A.inverse (H j) + ε) := by
  change (f,A) ∈ closure (regularPairs p D) at hA
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hA
  have hp : ∀ k, psd (u k).2 := by
    intro k
    obtain ⟨_,_,_,h⟩ := hu k
    exact response_psd hD h
  have h₂ : Tendsto (fun k => (u k).2) atTop (𝓝 A) := (continuous_snd.tendsto (f,A)).comp ht
  have hf : ∀ᶠ k in atTop, |(u k).1 - f| < ε := by
    have h₁ : Tendsto (fun k => (u k).1) atTop (𝓝 f) := (continuous_fst.tendsto (f,A)).comp ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h₁ ε hε
  have hF : ∀ᶠ k in atTop, ∀ i, quad (u k).2 (F i) < quad A (F i) + ε := by
    apply eventually_all.mpr
    intro i
    exact (((continuous_quad (F i)).tendsto _).comp h₂).eventually_lt_const
      (lt_add_of_pos_right _ hε)
  have hH : ∀ᶠ k in atTop, ∀ j,
      quad (u k).2.inverse (H j) < quad A.inverse (H j) + ε := by
    apply eventually_all.mpr
    intro j
    exact (((continuous_quad (H j)).tendsto _).comp (tendsto_inverse ha h₂)).eventually_lt_const
      (lt_add_of_pos_right _ hε)
  obtain ⟨k,hk,hfk,hFk,hHk⟩ :=
    ((eventually_pd_of_psd ha h₂ hp).and (hf.and (hF.and hH))).exists
  obtain ⟨c,hreg,hfrac,hB⟩ := hu k
  exact ⟨c,(u k).2,hreg,hB,hk,by rwa [hfrac],hFk,hHk⟩

theorem joint_insert (hloc : LocalTests) (hd : dimOK d)
    (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (hchar : ∀ c : Cell d, dualCharacterization c p)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D f F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  have hε₂ := half_pos hε
  obtain ⟨c,B,hreg,hB,hb,hfrac,hF,hH⟩ := joint_near hD ha hA F H hε₂
  obtain ⟨U,hU⟩ := regular_insert_pd hloc hd hD hB hb (hchar c) hreg F H hε₂
  refine ⟨U,hU.inside,hU.measurable,hU.regular, ?_, ?_, ?_⟩
  · have h := abs_sub_le (cubeFrac U) c.frac f
    linarith only [h, hfrac, hU.fraction]
  · intro i
    obtain ⟨z,hz,he⟩ := hU.upper i
    exact ⟨z,hz,by linarith only [he,hF i]⟩
  · intro j
    obtain ⟨y,hy,hs,he⟩ := hU.lower j
    exact ⟨y,hy,hs,by linarith only [he,hH j]⟩

end Milton.P8
