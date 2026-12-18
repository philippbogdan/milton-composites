import Milton.P9.BarDisplacement

/-!
# Finite joints on the same displacement and stress frame

Choose the joints once for the macroscopic strain. The resulting common
carrier then accommodates every stress in the retained space. The bound
is independent of the number and the radii of the bars.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {A B C δ : ℝ} {c : Cell d} {K : Set (X d)} {q : ι → Bar d}
  {J : ι → Set (X d)} {σ : ι → Field d}

namespace BarFrame
variable (h : BarFrame R p B δ c K a q)
include h

theorem finite_recover (hB : 0 ≤ B) (hC : 0 < C) (hA : 0 < A) (hq : ∀ j, (q j).Control A)
    (hj : ∀ j, FiniteJoint (q j).i p (J j) (σ j) C) {H : V d} (hH : H ∈ R) :
    ∃ z : Field d, ContDiff ℝ ∞ z ∧ periodic c.lattice z ∧
      (∫ x, z x ∂c.avg) = H ∧ (∀ x i, divStress z x i = 0) ∧
      (∀ x ∈ K, z x = H) ∧ (∀ x, ‖z x‖ ≤ (B*(1+A*C)) * ‖H‖) ∧
      ∀ x, z x ≠ 0 → x ∈ augmented c q J := by
  obtain ⟨y,hy,hp,hm,hd,hk,hb,hu,ht⟩ := h.recover H hH
  unfold Bar.axial at ht
  choose t ht hy' using ht
  let g := fun j => (q j).repair (t j) (σ j)
  have hg (j) : BarStress (q j) (g j) := (q j).repair_stress (t j) (hj j).correct
  have ho (j) : OnBar (q j) (g j) := (hg j).toOnBar
  obtain ⟨hs,hper,hmean,hdiv⟩ := h.patched_stress hy hp hm hd hg
  refine ⟨patched c.lattice a y g,hs,hper,hmean,hdiv,?_,?_,?_⟩
  · intro x hx
    exact (h.patched_solid y ho (h.solidK hx)).eq_of_nhds.trans (hk x hx)
  · intro x
    have he (j x) : ‖g j x‖ ≤ B * ‖H‖ * (A*C) :=
      ((hq j).repair_bound (hj j).bound (t j) x).trans
        (mul_le_mul_of_nonneg_right (ht j) (by positivity))
    exact (norm_add_le (y x) (insertions c.lattice a g x)).trans
      ((add_le_add (hb x) (h.insertions_bound ho (by positivity) he x)).trans (le_of_eq (by ring)))
  · intro x hx
    by_contra he
    have hz := h.patched_vanish (σ := fun _ => σ) hp hu hy' (fun _ j => (hj j).correct)
      (fun j z hz => Eventually.of_forall fun _ => (hj j).vanishes z hz) x he
    obtain ⟨_,hzero⟩ := hz.exists
    exact hx hzero

theorem finite_displace {E : V d} (hE : E ∈ Rᗮ) (hopt : ∀ i : Fin d, FiniteOption i p C) :
    ∃ (J : ι → Set (X d)) (σ : ι → Field d) (W : X d → X d),
      (∀ j, FiniteJoint (q j).i p (J j) (σ j) C) ∧
      ContDiff ℝ ∞ W ∧ periodic c.lattice W ∧
      (∀ x ∈ K, trialStrain E W x = 0) ∧
      ∀ x ∈ augmented c q J, ‖trialStrain E W x‖ ≤ 1 := by
  obtain ⟨w,hw,hp,hz,hend⟩ := h.motion E hE
  choose J σ u hj hu hb using fun j => Bar.finite_slide hw (hend j) (hopt _)
  let W := patched c.lattice a w u
  have hs : ContDiff ℝ ∞ W := h.patched_smooth hw hu
  have hper : periodic c.lattice W := patched_periodic hp _ _
  have hzero (x) (hx : x ∈ c.solid) : trialStrain E W x = 0 :=
    (trialStrain_eventuallyEq (h.patched_solid w hu hx) E).trans (hz x hx)
  refine ⟨J,σ,W,hj,hs,hper,fun x hx => hzero x (h.solidK hx),fun x hx => ?_⟩
  rcases hx with hx|hx
  · rw [hzero x hx,norm_zero]
    exact zero_le_one
  · obtain ⟨j,n,z,hz,he⟩ := mem_iUnion.mp hx
    have hm : (q j).point z ∈ (q j).region := ⟨z,(hj j).shape.inside hz,rfl⟩
    rw [← trialStrain_periodic (e := E) hs hper n x,← he]
    exact (congrArg norm (trialStrain_eventuallyEq (h.patched_local w hu hm) E)).le.trans
      (hb j z hz)

end BarFrame

theorem trial_of_finite (e : V d) (h : BarsAvailable (Submodule.span ℝ {e})ᗮ)
    (hjoint : ∀ (i : Fin d) (p : ℝ → ℝ), ContDiff ℝ ∞ p → tsupport p ⊆ Ioo (-1:ℝ) 1 →
      (∫ s, p s) = 1 → (∫ s, s*p s) = 0 → ∃ C, 0 < C ∧ FiniteOption i p C) :
    TrialAvailable e := by
  obtain ⟨p,hs,ht,hm,hz,B,hB,hframe⟩ := h
  obtain ⟨A,hA,hq⟩ := Bar.control_exists d B
  obtain ⟨C,hC,hopt⟩ := joint_uniform (fun i => hjoint i p hs ht hm hz)
    (fun _ _ _ h he => h.mono he)
  refine ⟨B*(1+A*C)+1,by positivity,fun δ hδ => ?_⟩
  obtain ⟨ι,inst,c,K,a,q,h⟩ := hframe δ hδ
  have he : e ∈ (Submodule.span ℝ {e})ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self e
  obtain ⟨J,σ,W,hj,hw,hp,hzero,hcost⟩ := h.finite_displace he hopt
  refine ⟨c.lattice,K,W,h.openK,h.inside,h.large,hw,hp,hzero,fun H hH => ?_⟩
  obtain ⟨y,hy,hper,hmean,hd,hk,hb,hu⟩ := h.finite_recover hB hC hA
    (fun j => hq (q j) (h.slopes j)) hj
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hH)
  refine ⟨y,hy,hper,hmean,hd,hk,fun x => (hb x).trans ?_,fun x hx => (hcost x (hu x hx)).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · exact le_add_of_nonneg_left (by positivity)

end Milton.P9
