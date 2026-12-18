import Milton.P4.Realize

/-!
# Uniform sampling without choosing a measurable eigenbasis

A finite continuous approximation supplies the regions. Choose one
mixture in each region. If the region meets the set of strict gain,
choose the representative from that intersection. A bound on the
diameter controls every field value in the region.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix Patch Partition
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius

/-- Scalar approximation with exact zero extension. -/
def Near (S : Set T) (u : H) (f : T → ℝ) (η : ℝ) : Prop :=
  ∀ᵐ x : T, (x ∈ S → ‖u x - (f x:ℂ)‖ ≤ η) ∧ (x ∉ S → u x = 0)

namespace Near

variable {S B : Set T} {u v : H} {f : T → ℝ} {η : ℝ}

theorem merge (hu : Near S u f η) (hv : Near B v f η) (hd : Disjoint S B) :
    Near (S ∪ B) (u+v) f η := by
  filter_upwards [hu,hv,Lp.coeFn_add u v] with x hx hy he
  rw [he, Pi.add_apply]
  constructor
  · rintro (h | h)
    · rw [hy.2 (disjoint_left.mp hd h), add_zero]
      exact hx.1 h
    · rw [hx.2 (disjoint_left.mp hd.symm h), zero_add]
      exact hy.1 h
  · intro h
    rw [hx.2 (fun ha => h (.inl ha)), hy.2 (fun hb => h (.inr hb)), zero_add]

theorem value (hs : MeasurableSet S) (a : ℝ) (h : ∀ x ∈ S, |a - f x| ≤ η) :
    Near S ((a:ℂ) • mask S) f η := by
  filter_upwards [indicator2_ae hs, Lp.coeFn_smul (a:ℂ) (mask S)] with x hm hu
  rw [hu, Pi.smul_apply, mask, hm, smul_eq_mul]
  constructor
  · intro hx
    rw [ite_eq_left hx, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h x hx
  · intro hx
    rw [ite_eq_right hx, mul_zero]

theorem column (hs : MeasurableSet S) (A : Mat) (i j : Ix)
    (h : ∀ x ∈ S, |A j i - f x| ≤ η) :
    Near S (col S A i j) f η := value hs _ h

theorem norm (hu : Near S u f η) (hη : 0 ≤ η)
    (hv : ∀ᵐ x : T, v x = if x ∈ S then (f x:ℂ) else 0) :
    ‖u-v‖ ≤ η := by
  have hr : ‖(η:ℂ) • mode 0‖ = η := by
    rw [norm_smul, mode_norm, mul_one, Complex.norm_of_nonneg hη]
  refine (Lp.norm_le_norm_of_ae_le (g := (η:ℂ) • mode 0) ?_).trans hr.le
  filter_upwards [hu, hv, Lp.coeFn_sub u v, Lp.coeFn_smul (η:ℂ) (mode 0),
    Lp.coeFn_const 2 (volume : Measure T) (1:ℂ)] with x hx hy ha hb hc
  rw [ha,hb,Pi.sub_apply,Pi.smul_apply,mode_zero,hc,Function.const_apply,smul_eq_mul,mul_one,
    Complex.norm_of_nonneg hη,hy]
  by_cases hs : x ∈ S
  · rw [ite_eq_left hs]
    exact hx.1 hs
  · rw [ite_eq_right hs,hx.2 hs,sub_self,norm_zero]
    exact hη

end Near

variable {S B D : Set T} {F K : T → Mat} {L b g c η ε : ℝ}
  {p q : Partition}

/-- These are pointwise choices only. -/
structure Choices (L b g c η : ℝ) (F K : T → Mat) (D : Set T) : Prop where
  size : ∀ x, 6 * ‖F x‖ ≤ L
  select : ∀ x, ∃ s : Sample Mat, Mixture (F x) s ∧
    ‖s.E id - K x‖ ≤ η ∧
    2*b ≤ (s.E id).trace ∧ (s.E id).trace ≤ 1/2 ∧
    s.E area ≤ g ∧ (x ∈ D → s.E area ≤ g-c)

/-- A sample partition and a piecewise constant comparison for its current. -/
structure Sampled (L b g c η ε : ℝ) (F K : T → Mat) (D S : Set T) (p : Partition) : Prop where
  reg : p.region = S
  clean : Clean L p
  matrix : ∀ i j, Near S (p.field Label.F i j) (fun x => F x j i) η
  trace : Near S (p.scalar (fun l => l.F.trace)) (fun x => (F x).trace) (3*η)
  avg : 2*b*volume.real S ≤ p.total trU
  cap : p.total trU ≤ (1/2)*volume.real S
  area : p.total signed ≤ g*volume.real S - c*volume.real (S ∩ D)
  comparison : ∃ V : Ix → W, (∀ i j, Near S (V i j) (fun x => K x j i) (2*η)) ∧
    ∀ i, ‖G.starProjection (p.field Label.U i - V i)‖ ≤ ε

namespace Sampled

theorem meas (hp : Sampled L b g c η ε F K D S p) : MeasurableSet S :=
  hp.reg ▸ hp.clean.meas

theorem merge (hp : Sampled L b g c η (ε/2) F K D S p)
    (hq : Sampled L b g c η (ε/2) F K D B q)
    (hd : Disjoint S B) (hm : MeasurableSet D) :
    Sampled L b g c η ε F K D (S ∪ B) (.join p q) := by
  refine ⟨by rw [region,hp.reg,hq.reg],
    .join hp.clean hq.clean (by rw [hp.reg,hq.reg]; exact hd),
    fun i j => (hp.matrix i j).merge (hq.matrix i j) hd, hp.trace.merge hq.trace hd,
    ?_,?_,?_,?_⟩
  · rw [measureReal_union hd hq.meas,mul_add,total]
    exact add_le_add hp.avg hq.avg
  · rw [measureReal_union hd hq.meas,mul_add,total]
    exact add_le_add hp.cap hq.cap
  · rw [measureReal_union hd hq.meas, union_inter_distrib_right,
      measureReal_union (hd.mono inter_subset_left inter_subset_left) (hq.meas.inter hm), total]
    linarith only [hp.area,hq.area]
  · obtain ⟨V,hv,hw⟩ := hp.comparison
    obtain ⟨V',hv',hw'⟩ := hq.comparison
    refine ⟨V + V', fun i j => (hv i j).merge (hv' i j) hd, fun i => ?_⟩
    rw [field, Pi.add_apply, show p.field Label.U i + q.field Label.U i - (V i + V' i) =
        (p.field Label.U i - V i) + (q.field Label.U i - V' i) by abel, map_add]
    exact (norm_add_le _ _).trans (by linarith only [hw i, hw' i])

end Sampled

private theorem scalar_distance {A B : Mat} (h : ‖A-B‖ ≤ η) (i j : Ix) :
    |A j i - B j i| ≤ η := by
  rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
  exact (entry_le _ _ _).trans h

private theorem select_point (S D : Set T) :
    ∃ y : T, (S.Nonempty → y ∈ S) ∧ ((S ∩ D).Nonempty → y ∈ D) := by
  by_cases h : (S ∩ D).Nonempty
  · obtain ⟨y,hy,hd⟩ := h
    exact ⟨y, fun _ => hy, fun _ => hd⟩
  by_cases h' : S.Nonempty
  · exact ⟨h'.choose, fun _ => h'.choose_spec, fun he => (h he).elim⟩
  exact ⟨0, fun he => (h' he).elim, fun he => (h he).elim⟩

theorem sample_region (w : Choices L b g c η F K D)
    (hs : MeasurableSet S) (hc : 0 ≤ c) (he : 0 < ε)
    (hF : ∀ x ∈ S, ∀ y ∈ S, ‖F y - F x‖ ≤ η)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K y - K x‖ ≤ η) :
    ∃ p, Sampled L b g c η ε F K D S p := by
  obtain ⟨y,hy,hd⟩ := select_point S D
  obtain ⟨s,h,heq,hmin,hmax,h₀,h₁⟩ := w.select y
  obtain ⟨p,hp⟩ := realize h (w.size y) hs he
  refine ⟨p, hp.reg, hp.clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hp.matrix]
    exact Near.column hs _ _ _ fun x hx =>
      scalar_distance (hF _ hx _ (hy ⟨_,hx⟩)) i j
  · rw [hp.tr]
    refine Near.value hs _ fun x hx => ?_
    rw [← Real.norm_eq_abs, ← trace_sub]
    exact (Milton.P4.trace_le _).trans
      (mul_le_mul_of_nonneg_left (hF _ hx _ (hy ⟨_,hx⟩)) (by norm_num))
  · rw [hp.selected]
    exact mul_le_mul_of_nonneg_right hmin measureReal_nonneg
  · rw [hp.selected]
    exact mul_le_mul_of_nonneg_right hmax measureReal_nonneg
  · rw [hp.area]
    by_cases ht : (S ∩ D).Nonempty
    · have hh := mul_le_mul_of_nonneg_right (h₁ (hd ht))
        (show 0 ≤ volume.real S from measureReal_nonneg)
      have hsub := measureReal_mono (μ := volume) (show S ∩ D ⊆ S from inter_subset_left)
      linarith only [hh,mul_le_mul_of_nonneg_left hsub hc]
    · rw [not_nonempty_iff_eq_empty.mp ht, measureReal_empty, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right h₀ measureReal_nonneg
  · refine ⟨col S (s.E id), ?_, fun i => (hp.current i).le⟩
    intro i j
    refine Near.column hs _ _ _ fun x hx => scalar_distance ?_ i j
    refine (norm_sub_le_norm_sub_add_norm_sub _ (K y) _).trans ?_
    linarith only [heq, hK _ hx _ (hy ⟨_,hx⟩)]

theorem sample_cover {ι : Type} (w : Choices L b g c η F K D)
    (hs : MeasurableSet S) (hd : MeasurableSet D) (hc : 0 ≤ c) (he : 0 < ε)
    (U : ι → Set T) (hu : ∀ i, MeasurableSet (U i))
    (hF : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖F y - F x‖ ≤ η)
    (hK : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖K y - K x‖ ≤ η)
    (I : Finset ι) (hI : ∀ x ∈ S, ∃ i ∈ I, x ∈ U i) :
    ∃ p, Sampled L b g c η ε F K D S p := by
  induction I using Finset.induction_on generalizing S ε with
  | empty =>
    have hn (x : T) (hx : x ∈ S) : False := by simpa using hI x hx
    exact sample_region w hs hc he (fun x hx => (hn x hx).elim) (fun x hx => (hn x hx).elim)
  | insert i I hi ih =>
    obtain ⟨p,hp⟩ := sample_region w (hs.inter (hu i)) hc (half_pos he)
      (fun x hx y hy => hF i x hx.2 y hy.2) (fun x hx y hy => hK i x hx.2 y hy.2)
    obtain ⟨q,hq⟩ := ih (S := S \ U i) (hs.diff (hu i)) (half_pos he) (by
      intro x hx
      obtain ⟨j,hj,he⟩ := hI x hx.1
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact (hx.2 he).elim
      · exact ⟨j,h,he⟩)
    have heq : (S ∩ U i) ∪ (S \ U i) = S := by
      ext x
      simp only [mem_union,mem_inter_iff,mem_sdiff]
      tauto
    have hd' : Disjoint (S ∩ U i) (S \ U i) := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    exact ⟨.join p q, heq ▸ hp.merge hq hd' hd⟩

/-- Pull back a finite cover of a compact parameter domain. -/
theorem sample_compact {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {B₀ : Set X} (hB : IsCompact B₀) (π : T → X) (hm : Measurable π) (hb : ∀ x, π x ∈ B₀)
    (F₀ K₀ : X → Mat) (hf : Continuous F₀) (hk : Continuous K₀)
    (w : Choices L b g c η (F₀ ∘ π) (K₀ ∘ π) D)
    (hs : MeasurableSet S) (hd : MeasurableSet D) (hc : 0 ≤ c) (he : 0 < ε) (hη : 0 < η) :
    ∃ p, Sampled L b g c η ε (F₀ ∘ π) (K₀ ∘ π) D S p := by
  let O (z : X) := F₀ ⁻¹' Metric.ball (F₀ z) (η/2) ∩ K₀ ⁻¹' Metric.ball (K₀ z) (η/2)
  have ho (z : X) : IsOpen (O z) :=
    (Metric.isOpen_ball.preimage hf).inter (Metric.isOpen_ball.preimage hk)
  have hu : B₀ ⊆ ⋃ z, O z := by
    intro z _
    refine mem_iUnion.mpr ⟨z, ?_⟩
    simp [O,Metric.mem_ball,half_pos hη]
  obtain ⟨I,hI⟩ := hB.elim_finite_subcover O ho hu
  let U (z : X) := π ⁻¹' O z
  have hsmall {x y z : Mat} (hx : x ∈ Metric.ball z (η/2)) (hy : y ∈ Metric.ball z (η/2)) :
      ‖y-x‖ ≤ η := by
    have h₁ := Metric.mem_ball.mp hx
    have h₂ := Metric.mem_ball.mp hy
    rw [← dist_eq_norm]
    linarith only [h₁,h₂,dist_triangle y z x,dist_comm z x]
  refine sample_cover w hs hd hc he U (fun z => (ho z).measurableSet.preimage hm)
    (fun _ _ hx _ hy => hsmall hx.1 hy.1) (fun _ _ hx _ hy => hsmall hx.2 hy.2) I ?_
  intro x _
  obtain ⟨i,h⟩ := mem_iUnion.mp (hI (hb x))
  obtain ⟨hi,hy⟩ := mem_iUnion.mp h
  exact ⟨i,hi,hy⟩

end Milton.P4.Spatial
