import Milton.P9.BarRecovery

/-!
# Transverse jumps on the physical bars

A fixed bar can impose a large transformation on a displacement. Choose
the local bending accuracy after the bar and its jump have been fixed.
The load bounds, in contrast, are chosen uniformly over all these jumps.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {p : ℝ → ℝ} {i : Fin d} {C D : ℝ}

def FiniteOption (i : Fin d) (p : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (v : X d), v i = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ (J : Set (X d)) (σ : Field d) (u : X d → X d), FiniteJoint i p J σ C ∧
      ContDiff ℝ ∞ u ∧ (∀ x, x i ≤ -3/4 → u x = 0) ∧
      (∀ x, 3/4 ≤ x i → u x = v) ∧ ∀ x ∈ J, ‖sym (jac u x)‖ ≤ ε

theorem FiniteOption.mono (h : FiniteOption i p C) (hle : C ≤ D) : FiniteOption i p D := by
  intro v hv ε hε
  obtain ⟨J,σ,u,hj,hu⟩ := h v hv ε hε
  exact ⟨J,σ,u,⟨hj.shape,hj.correct,fun x => (hj.bound x).trans hle,hj.vanishes⟩,hu⟩

theorem FixedJoint.mono {J : Set (X d)} {σ : ℕ → Field d}
    (h : FixedJoint i p J σ C) (hle : C ≤ D) : FixedJoint i p J σ D :=
  ⟨h.shape,h.finite,h.correct,fun n => (h.bound n).trans hle,h.cauchy,h.vanishes,h.bend⟩

theorem joint_uniform {P : Fin d → ℝ → Prop} (h : ∀ i, ∃ C, 0 < C ∧ P i C)
    (hm : ∀ i C D, P i C → C ≤ D → P i D) : ∃ D, 0 < D ∧ ∀ i, P i D := by
  choose C hc hp using h
  have he := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hc i).le)
  refine ⟨(∑ i, C i) + 1,by positivity,fun i => hm _ _ _ (hp i) ?_⟩
  exact (Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right zero_le_one)

namespace Bar
variable {q : Bar d} {E : V d} {w : X d → X d} {J : Set (X d)}

theorem insert_spin (hw : ContDiff ℝ ∞ w) (hj : JointSet q.i J) {u v : X d}
    (ha : q.matching E w u v) {m : X d → X d} (hm : ContDiff ℝ ∞ m)
    (hlo : ∀ z, z q.i ≤ -3/4 → m z = 0)
    (hhi : ∀ z, 3/4 ≤ z q.i → m z = q.spin v) :
    ∃ r : X d → X d, OnBar q r ∧ ∀ z ∈ J,
      trialStrain E (fun x => w x + r x) (q.point z) =
        sym (jac (fun x => q.spin.symm (m (q.coord x))) (q.point z)) := by
  refine motion_insert hw hj ha (q.spin.symm.contDiff.comp (hm.comp q.smooth_coord)) ?_ ?_
  · intro z hz
    simp only [q.coord_point,hlo z hz,map_zero]
  · intro z hz
    simp only [q.coord_point,hhi z hz,ContinuousLinearEquiv.symm_apply_apply]

theorem finite_slide (hw : ContDiff ℝ ∞ w) (he : q.ends E w) (h : FiniteOption q.i p C) :
    ∃ (J : Set (X d)) (σ : Field d) (r : X d → X d),
      FiniteJoint q.i p J σ C ∧ OnBar q r ∧
        ∀ z ∈ J, ‖trialStrain E (fun x => w x + r x) (q.point z)‖ ≤ 1 := by
  obtain ⟨u,v,hv,ha⟩ := he
  obtain ⟨A,hA,hq⟩ := q.spin_bounds
  obtain ⟨J,σ,m,hj,hm,hl,hh,hb⟩ := h (q.spin v) ((q.spin_axis v).trans hv)
    (1/A) (by positivity)
  obtain ⟨r,hr,hf⟩ := insert_spin hw hj.shape (show q.matching E w u v from ha) hm hl hh
  refine ⟨J,σ,r,hj,hr,fun z hz => ?_⟩
  rw [hf z hz]
  refine ((hq m hm).1 z).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ hA).mp (hb z hz)

theorem fixed_slide (hw : ContDiff ℝ ∞ w) (he : q.ends E w)
    {σ : ℕ → Field d} (h : FixedJoint q.i p J σ C) {b : ℝ} (hb : 0 < b) :
    ∃ r : X d → X d, OnBar q r ∧
      (∫ x in q.point '' J, ‖trialStrain E (fun y => w y + r y) x‖^2) ≤ b := by
  obtain ⟨u,v,hv,ha⟩ := he
  obtain ⟨A,hA,hq⟩ := q.spin_bounds
  obtain ⟨m,hm,hl,hh,hm'⟩ := h.bend (q.spin v) ((q.spin_axis v).trans hv)
    (b/A) (by positivity)
  obtain ⟨r,hr,hf⟩ := insert_spin hw h.shape (show q.matching E w u v from ha) hm hl hh
  refine ⟨r,hr,le_trans ?_ (((hq m hm).2 J h.shape.compact).trans ?_)⟩
  · apply le_of_eq
    apply setIntegral_congr_fun (h.shape.compact.image q.smooth_point.continuous).measurableSet
    rintro _ ⟨z,hz,rfl⟩
    dsimp only
    rw [hf z hz]
  · rw [mul_comm]
    exact (le_div_iff₀ hA).mp hm'

end Bar
end Milton.P9
