import Milton.P9.Trials
import Milton.Common.CompactDerivative

/-!
# Compact loads and mean stress

The first moment of each component of the divergence is the negative
integral of the corresponding stress component. This gives exactly the
force and couple balances for every compact piece of the frame.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {σ τ : Field d} {f : X d → ℝ}

theorem divStress_add (hs : ContDiff ℝ ∞ σ) (ht : ContDiff ℝ ∞ τ) (x : X d) :
    divStress (fun y => σ y + τ y) x = divStress σ x + divStress τ x := by
  funext i
  rw [Pi.add_apply,divStress,divStress,divStress,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    partialX_add (contDiff_coeff hs i j) (contDiff_coeff ht i j) j x

theorem divStress_smul (hs : ContDiff ℝ ∞ σ) (a : ℝ) (x : X d) :
    divStress (fun y => a • σ y) x = a • divStress σ x := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,divStress,divStress,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change partialX j (fun y => a * (σ y).val (i,j)) x = _
  rw [partialX_mul (f := fun _ => a) contDiff_const (contDiff_coeff hs i j),
    partialX_const,mul_zero,add_zero]

theorem smooth_divStress (hs : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (divStress σ) :=
  contDiff_pi.mpr fun i => ContDiff.sum fun j _ =>
    partialX_contDiff (contDiff_coeff hs i j) j

theorem support_divStress (σ : Field d) : tsupport (divStress σ) ⊆ tsupport σ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  funext i
  apply Finset.sum_eq_zero
  intro j _
  exact image_eq_zero_of_notMem_tsupport (fun he => h
    (tsupport_comp_subset (g := coeff i j) (map_zero _) σ
      (tsupport_partialX_subset j (fun x => (σ x).val (i,j)) he)))

theorem compact_partial_moment (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i j : Fin d) :
    (∫ x, x i * partialX j f x) = -(if i = j then ∫ x, f x else 0) := by
  let P : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : ContDiff ℝ ∞ (fun x : X d => x i) := P.contDiff
  have hd (x : X d) : partialX j (fun y : X d => y i) x = if i = j then 1 else 0 := by
    change fderiv ℝ P x (Pi.single j 1) = _
    rw [P.hasFDerivAt.fderiv]
    change (Pi.single j (1:ℝ) : X d) i = _
    simp [Pi.single_apply]
  have he := integral_partialX_compact (hp.mul hs) hc.mul_left j
  have hi : Integrable (fun x => x i * partialX j f x) :=
    (hp.continuous.mul (partialX_contDiff hs j).continuous).integrable_of_hasCompactSupport
      (compact_partialX hc j).mul_left
  have hj := (hs.continuous.integrable_of_hasCompactSupport (μ := volume) hc).mul_const
    (if i = j then (1:ℝ) else 0)
  simp_rw [partialX_mul hp hs,hd] at he
  rw [integral_add hi hj,integral_mul_const] at he
  simpa only [mul_ite,mul_one,mul_zero] using eq_neg_of_add_eq_zero_left he

theorem compact_div_force (hs : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) (i : Fin d) :
    (∫ x, divStress σ x i) = 0 := by
  have h (j : Fin d) : HasCompactSupport (fun x => (σ x).val (i,j)) :=
    hc.comp_left (g := coeff i j) (map_zero _)
  unfold divStress
  rw [integral_finsetSum _ (fun j _ =>
    (partialX_contDiff (contDiff_coeff hs i j) j).continuous.integrable_of_hasCompactSupport
      (compact_partialX (h j) j))]
  exact Finset.sum_eq_zero fun j _ =>
    integral_partialX_compact (contDiff_coeff hs i j) (h j) j

theorem compact_div_moment (hs : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) (i j : Fin d) :
    (∫ x, x j * divStress σ x i) = -(∫ x, σ x).val (i,j) := by
  have h (k : Fin d) : HasCompactSupport (fun x => (σ x).val (i,k)) :=
    hc.comp_left (g := coeff i k) (map_zero _)
  have hi (k : Fin d) (_ : k ∈ Finset.univ) :
      Integrable (fun x => x j * partialX k (fun y => (σ y).val (i,k)) x) :=
    ((continuous_apply j).mul (partialX_contDiff (contDiff_coeff hs i k) k).continuous
      ).integrable_of_hasCompactSupport (compact_partialX (h k) k).mul_left
  simp only [divStress,Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  simp_rw [fun k => compact_partial_moment (contDiff_coeff hs i k) (h k) j k]
  rw [Finset.sum_neg_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ j)]
  exact congrArg Neg.neg ((coeff i j).integral_comp_comm
    (hs.continuous.integrable_of_hasCompactSupport hc))

theorem compact_div_couple (hs : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) (i j : Fin d) :
    (∫ x, x i * divStress σ x j) = (∫ x, x j * divStress σ x i) := by
  rw [compact_div_moment hs hc,compact_div_moment hs hc,(∫ x, σ x).property]

theorem compact_div_zero (hs : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ)
    (hd : ∀ x i, divStress σ x i = 0) : (∫ x, σ x) = 0 := by
  ext ⟨i,j⟩
  change (∫ x, σ x).val (i,j) = 0
  simpa only [hd,mul_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] using
    compact_div_moment hs hc i j

end Milton.P9
