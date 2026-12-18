import Milton.P9.BranchGeometry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A child carries a scaled, smooth, self-equilibrated correction.
The copied stress is smooth across all edges since each correction
vanishes on a neighborhood of the reference boundary. -/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {σ τ : Field d}

theorem integral_get {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Child i) (f : X d → E) :
    (∫ x, f (get a x)) = (radius d)^d • (∫ x, f x) := by
  unfold get
  rw [integral_sub_right_eq_self (fun y => f ((radius d)⁻¹ • y)) (center a),
    Measure.integral_comp_inv_smul,abs_of_pos (pow_pos (radius_pos d) _)]
  simp [X]

theorem setIntegral_put (a : Child i) {S : Set (X d)} (hs : IsCompact S) (f : X d → ℝ) :
    (∫ x in put a '' S, f x) = radius d ^ d * ∫ x in S, f (put a x) := by
  have he : (put a '' S).indicator f = (S.indicator (fun x => f (put a x))) ∘ get a := by
    funext x
    have h : x ∈ put a '' S ↔ get a x ∈ S := by
      constructor
      · rintro ⟨z,hz,rfl⟩
        rwa [get_put]
      · exact fun hx => ⟨_,hx,put_get a x⟩
    rw [Function.comp_apply]
    by_cases hx : x ∈ put a '' S
    · rw [indicator_of_mem hx,indicator_of_mem (h.mp hx),put_get]
    · rw [indicator_of_notMem hx,indicator_of_notMem (mt h.mpr hx)]
  rw [← integral_indicator (hs.image (smooth_put a).continuous).measurableSet,he]
  simp only [Function.comp_def]
  rw [integral_get,integral_indicator hs.measurableSet,smul_eq_mul]

theorem get_deriv (a : Child i) (x : X d) :
    HasFDerivAt (get a) ((radius d)⁻¹ • ContinuousLinearMap.id ℝ (X d)) x :=
  ((hasFDerivAt_id x).sub_const (center a)).fun_const_smul _

theorem compact_correction (h : LocalCorrection σ) : HasCompactSupport σ :=
  (show IsCompact (barBox d) from isCompact_Icc).of_isClosed_subset
    (isClosed_tsupport _) (h.inside.trans interior_subset)

theorem integrable_correction (h : LocalCorrection σ) : Integrable σ :=
  h.smooth.continuous.integrable_of_hasCompactSupport (compact_correction h)

theorem compact_sq {f : Field d} (h : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) := by
  apply (h.norm.pow 2).integrable_of_hasCompactSupport
  apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
  exact tsupport_comp_subset (g := fun y : V d => ‖y‖ ^ 2) (by simp) f

theorem integrable_cost (h : LocalCorrection σ) : Integrable (fun x => ‖σ x‖ ^ 2) :=
  compact_sq h.smooth.continuous (compact_correction h)

theorem integrable_diff_cost (h : LocalCorrection σ) (g : LocalCorrection τ) :
    Integrable (fun x => ‖σ x - τ x‖ ^ 2) :=
  compact_sq (h.smooth.continuous.sub g.smooth.continuous)
    ((compact_correction h).sub (compact_correction g))

theorem correction_zero : LocalCorrection (0 : Field d) := by
  refine ⟨contDiff_const,by simp,?_,by simp⟩
  intro x j
  unfold divStress
  exact Finset.sum_eq_zero fun k _ => partialX_const _ _ _

theorem correction_add (h : LocalCorrection σ) (g : LocalCorrection τ) :
    LocalCorrection (σ + τ) := by
  refine ⟨h.smooth.add g.smooth,(tsupport_add σ τ).trans (union_subset h.inside g.inside),?_,?_⟩
  · intro x j
    have hh : divStress (σ + τ) x j = divStress σ x j + divStress τ x j := by
      unfold divStress
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      exact fun k _ => partialX_add (contDiff_coeff h.smooth _ _) (contDiff_coeff g.smooth _ _) k x
    rw [hh,h.div,g.div,add_zero]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_correction h) (integrable_correction g),h.mean,g.mean,add_zero]

theorem correction_sum {ι : Type} [Fintype ι] {s : ι → Field d}
    (h : ∀ j, LocalCorrection (s j)) : LocalCorrection (∑ j, s j) := by
  classical
  suffices ∀ T : Finset ι, LocalCorrection (∑ j ∈ T, s j) from this _
  intro T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact correction_zero
  | insert j T hj ih => rw [Finset.sum_insert hj]; exact correction_add (h j) ih

def copy (a : Child i) (σ : Field d) : Field d := fun x => gain d • σ (get a x)

def replicas (i : Fin d) (σ : Field d) : Field d := ∑ a : Child i, copy a σ

theorem support_copy (a : Child i) (h : LocalCorrection σ) :
    tsupport (copy a σ) ⊆ box a := by
  apply (tsupport_smul_subset_right (fun _ => gain d) (σ ∘ get a)).trans
  apply (tsupport_comp_subset_preimage σ (smooth_get a).continuous).trans
  exact fun _ hx => (in_child a).mpr (interior_subset (h.inside hx))

theorem copy_off (a : Child i) (h : LocalCorrection σ) {x : X d} (hx : x ∉ box a) :
    copy a σ x = 0 := by
  by_contra hn
  exact hx (support_copy a h (subset_tsupport _ hn))

theorem copy_correct (a : Child i) (h : LocalCorrection σ) : LocalCorrection (copy a σ) := by
  refine ⟨(h.smooth.comp (smooth_get a)).const_smul _,
    (support_copy a h).trans (box_inside a),?_,?_⟩
  · intro x j
    have he := congrArg (fun r => gain d * ((radius d)⁻¹ * r)) (h.div (get a x) j)
    simp only [divStress,Finset.mul_sum,mul_zero] at he
    rw [divStress,← he]
    apply Finset.sum_congr rfl
    intro k _
    let A (y : X d) := (σ y).val (j,k)
    have hd : DifferentiableAt ℝ A (get a x) :=
      (contDiff_coeff h.smooth j k).differentiable (by simp) _
    have hd' := ((hd.hasFDerivAt.comp x (get_deriv a x)).fun_const_smul (gain d)).fderiv
    change fderiv ℝ (fun x => gain d • (A ∘ get a) x) x (Pi.single k 1) = _
    rw [hd',smul_apply,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul,smul_eq_mul]
    rfl
  · simp only [copy]
    rw [integral_smul,integral_get,h.mean,smul_zero,smul_zero]

theorem replicas_correct (i : Fin d) (h : LocalCorrection σ) :
    LocalCorrection (replicas i σ) :=
  correction_sum (fun a => copy_correct a h)

theorem replicas_at (a : Child i) (h : LocalCorrection σ) {x : X d} (hx : x ∈ box a) :
    replicas i σ x = copy a σ x := by
  rw [replicas,Finset.sum_apply,Finset.sum_eq_single a]
  · intro b _ hb
    exact copy_off b h (disjoint_left.mp (disjoint_box hb.symm) hx)
  · simp

theorem replicas_off (h : LocalCorrection σ) {x : X d} (hx : ∀ a : Child i, x ∉ box a) :
    replicas i σ x = 0 := by
  rw [replicas,Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ => copy_off a h (hx a)

end Milton.P9.Branch
