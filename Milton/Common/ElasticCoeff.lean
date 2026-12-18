import Milton.Defs.Elastic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Periodic smooth test fields

Matrix components are continuous linear maps. A classical divergence
calculation certifies stress equilibrium against all weak displacements.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {L : Lattice d} {w : X d → X d}

theorem periodic_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X d → E} (hs : Differentiable ℝ f) (hp : periodic L f) :
    periodic L (fderiv ℝ f) := by
  intro n x
  let a := L (fun i => ↑(n i))
  have ha : HasFDerivAt (fun x => x + a) (ContinuousLinearMap.id ℝ (X d)) x :=
    (hasFDerivAt_id x).add_const a
  have hc : HasFDerivAt (f ∘ (fun x => x + a)) (fderiv ℝ f (x + a)) x :=
    (hs (x + a)).hasFDerivAt.comp x ha
  have he : f ∘ (fun x => x + a) = f := funext (hp n)
  rw [he] at hc
  exact hc.unique (hs x).hasFDerivAt

/-- The full displacement gradient, with coordinate derivative in the second index. -/
def jac (w : X d → X d) (x : X d) : Array₂ d :=
  fun i j => fderiv ℝ w x (Pi.single j 1) i

theorem periodic_jac (hs : ContDiff ℝ 1 w) (hp : periodic L w) :
    periodic L (jac w) := by
  intro n x
  unfold jac
  rw [periodic_fderiv (hs.differentiable one_ne_zero) hp n x]

theorem continuous_jac (hs : ContDiff ℝ 1 w) : Continuous (jac w) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  exact (continuous_apply i).comp ((hs.continuous_fderiv one_ne_zero).clm_apply
    continuous_const)

theorem jac_entry (hs : ContDiff ℝ 1 w) (x : X d) (i j : Fin d) :
    jac w x i j = fderiv ℝ (fun u => w u i) x (Pi.single j 1) := by
  let ev : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : HasFDerivAt (fun u => w u i) (ev.comp (fderiv ℝ w x)) x :=
    ev.hasFDerivAt.comp x ((hs.differentiable one_ne_zero) x).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem ae_period_cell (L : Lattice d) :
    ∀ᵐ x ∂periodMeasure L, x ∈ L '' Icc (0 : X d) (fun _ => (1 : ℝ)) := by
  unfold periodMeasure
  apply (ae_map_iff L.continuous.aemeasurable (p := fun x => x ∈ L '' Icc (0 : X d) (fun _ => (1 : ℝ)))
    ((isCompact_Icc.image L.continuous).measurableSet)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact mem_image_of_mem L hx

theorem memLp_period_continuous {E : Type*} [NormedAddCommGroup E] (L : Lattice d)
    {f : X d → E} (hf : Continuous f) : MemLp f 2 (periodMeasure L) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : X d) (fun _ => (1 : ℝ)))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let : IsFiniteMeasure (periodMeasure L) := by unfold periodMeasure; infer_instance
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0 : X d)) (b := fun _ => (1 : ℝ))).image
    L.continuous).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_period_cell L).mono fun x hx => hC x hx)

theorem integrable_period_continuous {E : Type*} [NormedAddCommGroup E] (L : Lattice d)
    {f : X d → E} (hf : Continuous f) : Integrable f (periodMeasure L) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : X d) (fun _ => (1 : ℝ)))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let : IsFiniteMeasure (periodMeasure L) := by unfold periodMeasure; infer_instance
  exact (memLp_period_continuous L hf).integrable (by norm_num)

/-- A symmetric stress does the same work against the full gradient. -/
theorem inner_sym_contract (G : Array₂ d) (Y : V d) :
    ⟪sym G, Y⟫_ℝ = ∑ i, ∑ j, G i j * Y.val (i,j) := by
  change ⟪(sym G).val, Y.val⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hswap : (∑ i, ∑ j, G j i * Y.val (i,j)) = ∑ i, ∑ j, G i j * Y.val (i,j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Y.property j i]
  calc
    _ = ∑ i, ∑ j, (G i j * Y.val (i,j) / 2 + G j i * Y.val (i,j) / 2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      change Y.val (i,j) * ((G i j + G j i) / 2) = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, hswap]
      ring

def coeff (i j : Fin d) : V d →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin d × Fin d => ℝ) (i,j)).comp (symSubspace d).subtypeL

theorem contDiff_coeff {y : Field d} (hs : ContDiff ℝ ∞ y) (i j : Fin d) :
    ContDiff ℝ ∞ (fun x => (y x).val (i,j)) :=
  (coeff i j).contDiff.comp hs

theorem stress_smooth {y : Field d} (c : Cell d) (H : V d)
    (hs : ContDiff ℝ ∞ y) (hp : periodic c.lattice y)
    (hm : (∫ x, y x ∂c.avg) = H)
    (hd : ∀ x i, ∑ j, fderiv ℝ (fun x => (y x).val (i,j)) x (Pi.single j 1) = 0) :
    stress c H y := by
  refine ⟨⟨hp,memLp_period_continuous _ hs.continuous,hm⟩, ?_⟩
  intro w G hw
  obtain ⟨_,_,hw,hG,hgrad⟩ := hw
  have hint (i j : Fin d) : Integrable (fun x => G x i j * (y x).val (i,j)) c.avg := by
    let ev : Array₂ d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i : Array₂ d →L[ℝ] X d)
    exact (hG.continuousLinearMap_comp ev).integrable_mul
      (memLp_period_continuous c.lattice (contDiff_coeff hs i j).continuous)
  have hint' (i j : Fin d) : Integrable (fun x => w x i *
      fderiv ℝ (fun x => (y x).val (i,j)) x (Pi.single j 1)) c.avg := by
    exact (hw.continuousLinearMap_comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ)).integrable_mul
      (memLp_period_continuous c.lattice
        (((contDiff_coeff hs i j).continuous_fderiv (by simp)).clm_apply continuous_const))
  simp only [inner_sym_contract]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  have hzero : (∑ j, ∫ x, w x i * fderiv ℝ (fun x => (y x).val (i,j)) x
      (Pi.single j 1) ∂c.avg) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hint' i j)]
    simp only [← Finset.mul_sum, hd, mul_zero, integral_zero]
  rw [← neg_zero, ← hzero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hgrad _ (contDiff_coeff hs i j) (fun n x => congrArg (coeff i j) (hp n x)) i j

end Milton.Elastic
