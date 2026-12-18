import Milton.Common.PeriodicKernel
import Milton.Common.StressPotential
import Milton.Common.SmoothElastic

/-!
# Convolution of fields in physical coordinates

All smoothing uses the same scalar convolution kernel. The weak gradient
equation and the equilibrium test imply classical compatibility and
equilibrium, respectively, after convolution.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology Milton.P8
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {L : Lattice d} {c : Cell d} {k f : X d → ℝ} {z : Field d}
  {w : X d → X d} {G : X d → Array₂ d} {H : V d}

attribute [local instance] probability_period

theorem conv_eq_translate (L : Lattice d) (k f : X d → ℝ) :
    conv L k f = translateAvg (periodMeasure L) (fun y => -y) f k := by
  funext x
  unfold conv translateAvg
  apply integral_congr_ae
  filter_upwards with y
  simp [smul_eq_mul, sub_eq_add_neg, mul_comm]

theorem conv_smooth (hs : ContDiff ℝ ∞ k) (hf : MemLp f 2 (periodMeasure L)) :
    ContDiff ℝ ∞ (conv L k f) := by
  rw [conv_eq_translate]
  exact contDiff_translateAvg measurable_neg (hf.integrable (by norm_num))
    ((periodBox_compact L).image continuous_neg)
    ((ae_period_cell L).mono fun y hy => mem_image_of_mem _ hy) hs

theorem conv_partialX (hs : ContDiff ℝ ∞ k) (hf : MemLp f 2 (periodMeasure L))
    (i : Fin d) : partialX i (conv L k f) = conv L (partialX i k) f := by
  rw [conv_eq_translate, conv_eq_translate]
  funext x
  exact fderiv_translateAvg_apply measurable_neg (hf.integrable (by norm_num))
    ((periodBox_compact L).image continuous_neg)
    ((ae_period_cell L).mono fun y hy => mem_image_of_mem _ hy)
    (hs.of_le (by simp)) x _

theorem conv_periodic (hp : periodic L k) (f : X d → ℝ) : periodic L (conv L k f) := by
  intro n x
  unfold conv
  apply integral_congr_ae
  filter_upwards with z
  rw [add_sub_right_comm, hp n]

theorem kernel_periodic (hp : periodic L k) (x : X d) : periodic L (fun z => k (x-z)) := by
  intro n z
  have hneg : L (fun i => (↑((-n) i) : ℝ)) = -L (fun i => ↑(n i)) := by
    rw [← map_neg]
    simp [Pi.neg_def]
  have h := hp (-n) (x-z)
  rw [hneg, ← sub_eq_add_neg, sub_sub] at h
  exact h

theorem kernel_smooth (hs : ContDiff ℝ ∞ k) (x : X d) :
    ContDiff ℝ ∞ (fun z => k (x-z)) := hs.comp (contDiff_const.sub contDiff_id)

theorem kernel_partialX (hs : ContDiff ℝ ∞ k) (x z : X d) (i : Fin d) :
    partialX i (fun y => k (x-y)) z = -partialX i k (x-z) := by
  have h : HasFDerivAt (fun y => k (x-y))
      ((fderiv ℝ k (x-z)).comp (-ContinuousLinearMap.id ℝ (X d))) z :=
    ((hs.differentiable (by simp) (x-z)).hasFDerivAt).comp z
      ((hasFDerivAt_id z).const_sub x)
  unfold partialX
  rw [h.fderiv]
  simp

def convField (L : Lattice d) (k : X d → ℝ) (A : Field d) : Field d :=
  fun x => sym fun i j => conv L k (entryFn A i j) x

theorem convField_entry (L : Lattice d) (k : X d → ℝ) (A : Field d) (i j : Fin d) :
    entryFn (convField L k A) i j = conv L k (entryFn A i j) := by
  funext x
  change (conv L k (entryFn A i j) x + conv L k (entryFn A j i) x) / 2 = _
  rw [entryFn_symm A j i]
  ring

theorem memLp_entryFn (hz : MemLp z 2 (periodMeasure L)) (i j : Fin d) :
    MemLp (entryFn z i j) 2 (periodMeasure L) :=
  hz.continuousLinearMap_comp (coeff i j)

theorem convField_smooth (hs : ContDiff ℝ ∞ k) (hz : MemLp z 2 (periodMeasure L)) :
    ContDiff ℝ ∞ (convField L k z) := by
  apply contDiff_of_entry
  intro i j
  rw [convField_entry]
  exact conv_smooth hs (memLp_entryFn hz i j)

theorem convField_periodic (hp : periodic L k) (z : Field d) :
    periodic L (convField L k z) := by
  intro n x
  unfold convField
  simp only [conv_periodic hp _ n x]

theorem stress_component (hy : stress c H z) {φ : X d → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hp : periodic c.lattice φ) (i : Fin d) :
    (∫ x, ∑ j, partialX j φ x * entryFn z i j x ∂c.avg) = 0 := by
  let w : X d → X d := fun x r => if r = i then φ x else 0
  have hw (r : Fin d) : (fun x => w x r) = if r = i then φ else fun _ => 0 := by
    by_cases hr : r = i <;> simp [w, hr]
  have hwc : ContDiff ℝ 1 w := by
    refine contDiff_pi.mpr fun r => ?_
    rw [hw]
    split
    · exact hs.of_le (by simp)
    · exact contDiff_const
  have hwp : periodic c.lattice w := by
    intro n x
    funext r
    simp only [w, hp n x]
  rw [← hy.2 _ _ (weakGradient_smooth c hwc hwp)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_sym_contract]
  symm
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [jac_entry hwc, hw, ite_eq_left rfl]
    rfl
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro j _
    rw [jac_entry hwc, hw, ite_eq_right hr]
    simp
  · simp

theorem convField_div (hy : stress c H z) (hs : ContDiff ℝ ∞ k)
    (hp : periodic c.lattice k) (x : X d) (i : Fin d) :
    ∑ j, partialX j (entryFn (convField c.lattice k z) i j) x = 0 := by
  have hz := hy.1.2.1
  have hi (j : Fin d) : Integrable (fun y => partialX j k (x-y) * entryFn z i j y) c.avg := by
    exact (memLp_period_continuous c.lattice (kernel_smooth
      (partialX_contDiff hs j) x).continuous).integrable_mul (memLp_entryFn hz i j)
  simp only [convField_entry, conv_partialX hs (memLp_entryFn hz i _), conv]
  change (∑ j, ∫ y, partialX j k (x-y) * entryFn z i j y ∂c.avg) = 0
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  have h := stress_component hy (kernel_smooth hs x) (kernel_periodic hp x) i
  simp only [kernel_partialX hs, neg_mul, Finset.sum_neg_distrib, integral_neg, neg_eq_zero] at h
  exact h

def convVector (L : Lattice d) (k : X d → ℝ) (w : X d → X d) : X d → X d :=
  fun x i => conv L k (fun y => w y i) x

theorem convVector_smooth (hs : ContDiff ℝ ∞ k) (hw : MemLp w 2 (periodMeasure L)) :
    ContDiff ℝ ∞ (convVector L k w) :=
  contDiff_pi.mpr fun i =>
    conv_smooth hs (hw.continuousLinearMap_comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))

theorem convVector_per (hp : periodic L k) (w : X d → X d) : periodic L (convVector L k w) :=
  fun n x => funext fun i => conv_periodic hp (fun y => w y i) n x

theorem convVector_jac (hs : ContDiff ℝ ∞ k) (hp : periodic c.lattice k)
    (hw : weakGradient c w G) (x : X d) (i j : Fin d) :
    jac (convVector c.lattice k w) x i j = conv c.lattice k (fun y => G y i j) x := by
  rw [jac_entry ((convVector_smooth hs hw.2.2.1).of_le (by simp))]
  change partialX j (conv c.lattice k (fun y => w y i)) x = _
  rw [conv_partialX hs (memLp_coord hw.2.2.1 i)]
  have h := hw.2.2.2.2 _ (kernel_smooth hs x) (kernel_periodic hp x) i j
  change (∫ y, G y i j * k (x-y) ∂c.avg) =
    -(∫ y, w y i * partialX j (fun z => k (x-z)) y ∂c.avg) at h
  simp only [kernel_partialX hs, mul_neg, integral_neg, neg_neg] at h
  simpa only [conv, Cell.avg, mul_comm] using h.symm


theorem convField_strain (hz : strain c H z) (hs : ContDiff ℝ ∞ k)
    (hp : periodic c.lattice k) (hone : ∀ x, (∫ y, k (x-y) ∂c.avg) = 1) :
    ∃ v : X d → X d, ContDiff ℝ ∞ v ∧ periodic c.lattice v ∧
      ∀ x, convField c.lattice k z x = H + sym (jac v x) := by
  obtain ⟨_, w, G, hw, ha⟩ := hz
  refine ⟨convVector c.lattice k w, convVector_smooth hs hw.2.2.1,
    convVector_per hp w, fun x => ?_⟩
  ext ⟨i,j⟩
  change entryFn (convField c.lattice k z) i j x = H.val (i,j) +
    (jac (convVector c.lattice k w) x i j + jac (convVector c.lattice k w) x j i)/2
  rw [convField_entry, convVector_jac hs hp hw, convVector_jac hs hp hw]
  have hmk := memLp_continuous c (kernel_smooth hs x).continuous
  have h1 (i j : Fin d) : Integrable (fun y => k (x-y) * G y i j) c.avg :=
    hmk.integrable_mul (memLp_entry hw.2.2.2.1 i j)
  have h2 : Integrable (fun y => k (x-y) * H.val (i,j)) c.avg :=
    (hmk.integrable (by norm_num)).mul_const _
  calc
    _ = ∫ y, k (x-y) * H.val (i,j) +
        (k (x-y) * G y i j + k (x-y) * G y j i)/2 ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [ha] with y hy
      unfold entryFn
      rw [hy]
      change k (x-y) * (H.val (i,j) + (G y i j + G y j i)/2) = _
      ring
    _ = _ := by
      have hAdd : Integrable (fun y => k (x-y) * G y i j + k (x-y) * G y j i) c.avg :=
        (h1 i j).add (h1 j i)
      rw [integral_add h2 (hAdd.div_const 2), integral_mul_const, hone x,
        integral_div, integral_add (h1 i j) (h1 j i), one_mul]
      rfl

theorem convField_mean (hs : ContDiff ℝ ∞ k) (hz : atMean c H z)
    (hm : ∀ f : X d → ℝ, MemLp f 2 c.avg → periodic c.lattice f →
      (∫ x, conv c.lattice k f x ∂c.avg) = ∫ x, f x ∂c.avg) :
    (∫ x, convField c.lattice k z x ∂c.avg) = H := by
  have hi : Integrable (convField c.lattice k z) c.avg :=
    integrable_period_continuous c.lattice (convField_smooth hs hz.2.1).continuous
  ext ⟨i,j⟩
  change coeff i j (∫ x, convField c.lattice k z x ∂c.avg) = coeff i j H
  rw [← hz.2.2]
  rw [← (coeff i j).integral_comp_comm (hz.2.1.integrable (by norm_num))]
  rw [← (coeff i j).integral_comp_comm hi]
  change (∫ x, entryFn (convField c.lattice k z) i j x ∂c.avg) =
    ∫ x, entryFn z i j x ∂c.avg
  rw [convField_entry]
  exact hm _ (memLp_entryFn hz.2.1 i j) (fun n x => congrArg (coeff i j) (hz.1 n x))

end Milton.Elastic
