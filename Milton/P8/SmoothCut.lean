import Milton.P8.Scale
import Milton.Common.PartialDeriv

/-! Normalize a physical compact equilibrium stress or symmetric
gradient in a patch. The displacement rescales with the length. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {c : Cell d} {q : Patch c.lattice} {L : Lattice d}
  {w : X d → X d} {τ : Field d}

private theorem place_deriv (q : Patch L) (x : X d) :
    HasFDerivAt q.place (q.side • ContinuousLinearMap.id ℝ (X d)) x :=
  ((hasFDerivAt_id x).fun_const_smul q.side).const_add q.base

theorem placed_support {E : Type*} [Zero E] {v : X d → E}
    (q : Patch L) (h : tsupport v ⊆ q.region) :
    tsupport (v ∘ q.place) ⊆ openCube d := by
  have ht : tsupport (v ∘ q.place) ⊆ q.place ⁻¹' tsupport v := by
    apply closure_minimal _ ((isClosed_tsupport v).preimage q.continuous_place)
    exact fun _ hx => subset_tsupport v hx
  intro x hx
  have hm := q.mem_region.mp (h (ht hx))
  rwa [q.coord_place] at hm

theorem placed_integral_zero {q : Patch L} (h : tsupport τ ⊆ q.region)
    (hm : (∫ x, τ x) = 0) :
    (∫ x in openCube d, (τ ∘ q.place) x) = 0 := by
  have he : (∫ x in q.region, τ x ∂periodMeasure L) = 0 := by
    rw [periodMeasure_eq_restrict,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset q.region_subset,integral_smul_measure]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by_contra fun hy => hx (h (subset_tsupport τ hy))),hm,smul_zero]
  have hs := integral_patch_comp q (τ ∘ q.place)
  simp only [Function.comp_apply,Patch.place_coord,he] at hs
  exact (smul_eq_zero.mp hs.symm).resolve_left q.share_pos.ne'

theorem placed_bound (q : Patch c.lattice) (hc : Continuous τ) :
    (∫ x in openCube d, ‖(τ ∘ q.place) x‖ ^ 2) ≤
      (∫ x, ‖τ x‖ ^ 2 ∂c.avg) / q.share := by
  rw [le_div_iff₀ q.share_pos,mul_comm]
  have he := integral_patch_comp q (fun x => ‖(τ ∘ q.place) x‖ ^ 2)
  simp only [Function.comp_apply,Patch.place_coord,smul_eq_mul] at he
  apply he.symm.trans_le
  exact setIntegral_le_integral
    ((memLp_continuous c hc).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _)

theorem Piece.stress (q : Patch c.lattice)
    (hs : ContDiff ℝ ∞ τ) (ht : tsupport τ ⊆ q.region)
    (hm : (∫ x, τ x) = 0)
    (hd : ∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = 0) :
    Piece c .rigid (τ ∘ q.place) := by
  have hs' := hs.comp (q.contDiff_place (n := ∞))
  have ht' := placed_support q ht
  have hd' (x : X d) (i : Fin d) :
      ∑ j, fderiv ℝ (fun y => (τ (q.place y)).val (i,j)) x (Pi.single j 1) = 0 := by
    have h := congrArg (fun r => q.side * r) (hd (q.place x) i)
    simp only [mul_zero,Finset.mul_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    have hj := ((contDiff_coeff hs i j).differentiable (by simp) (q.place x)).hasFDerivAt
    have hv := hj.comp x (place_deriv q x)
    change fderiv ℝ ((fun y => (τ y).val (i,j)) ∘ q.place) x _ = _
    rw [hv.fderiv,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul]
    rfl
  refine ⟨hs'.continuous,ht',fun r => ?_⟩
  exact stress_smooth c 0 (r.contDiff_liftField ht' hs')
    (r.periodic_liftField _) (by
      rw [Cell.avg,r.integral_liftField ht' hs'.continuous,placed_integral_zero ht hm,smul_zero])
    (r.liftField_div_free ht' hs' hd')

private theorem scaled_jac (q : Patch L) (hs : ContDiff ℝ ∞ w) (x : X d) :
    jac (fun y => q.side⁻¹ • w (q.place y)) x = jac w (q.place x) := by
  have hw := ((hs.differentiable (by simp) (q.place x)).hasFDerivAt.comp x (place_deriv q x))
  have he := (hw.fun_const_smul q.side⁻¹).fderiv
  funext i j
  unfold jac
  change fderiv ℝ (fun y => q.side⁻¹ • (w ∘ q.place) y) x (Pi.single j 1) i = _
  rw [he,smul_apply,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_smul,inv_smul_smul₀ q.side_pos.ne']

private theorem sym_jac_support (hs : tsupport w ⊆ openCube d) :
    tsupport (fun x => sym (jac w x)) ⊆ openCube d := by
  apply Subset.trans _ hs
  apply closure_minimal _ (isClosed_tsupport w)
  intro x hx
  by_contra hn
  have h := notMem_tsupport_iff_eventuallyEq.mp hn
  have hw : fderiv ℝ w x = 0 := by rw [h.fderiv_eq,fderiv_zero]; rfl
  have hj : jac w x = 0 := by funext i j; rw [jac,hw]; rfl
  exact hx (by change sym (jac w x) = 0; rw [hj,sym_zero])

theorem Piece.strain (q : Patch c.lattice) (hs : ContDiff ℝ ∞ w)
    (ht : tsupport w ⊆ q.region) :
    Piece c .void ((fun x => sym (jac w x)) ∘ q.place) := by
  let v (x : X d) := q.side⁻¹ • w (q.place x)
  have hv : ContDiff ℝ ∞ v := (hs.comp q.contDiff_place).const_smul _
  have hvt : tsupport v ⊆ openCube d :=
    (tsupport_comp_subset (g := fun z : X d => q.side⁻¹ • z) (smul_zero _) (w ∘ q.place)).trans
      (placed_support q ht)
  have he : (fun x => sym (jac w x)) ∘ q.place = (fun x => sym (jac v x)) := by
    funext x
    exact congrArg sym (scaled_jac q hs x).symm
  rw [he]
  refine ⟨(symMap d).continuous.comp (continuous_jac (hv.of_le (by simp))),
    sym_jac_support hvt,fun r => ?_⟩
  have hcont : ContDiff ℝ 1 (fun x => r.side • r.liftField v x) :=
    ((r.contDiff_liftField hvt hv).const_smul _).of_le (by simp)
  have hper : periodic c.lattice (fun x => r.side • r.liftField v x) :=
    fun n x => congrArg (r.side • ·) (r.periodic_liftField v n x)
  have hx := strain_smooth c 0 hcont hper
  simp only [zero_add,r.jac_scaled hvt hv] at hx
  exact hx

end Milton.P8.Transport
