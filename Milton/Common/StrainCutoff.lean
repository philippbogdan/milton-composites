import Milton.P8.Korn
import Milton.Common.SmoothElastic
import Milton.Common.L2Bound
import Milton.Common.SmoothCutoff

/-! A compactly supported smooth displacement whose symmetric gradient
equals a given periodic test on a compact set. Subtracting the mean and
using periodic Korn-Poincaré makes the bound uniform in the test. -/

noncomputable section
namespace Milton.Elastic

open Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d}

namespace StrainCutoff

def auxCell (L : Lattice d) : Cell d where
  lattice := L
  solid := univ
  measurable := MeasurableSet.univ.nullMeasurableSet
  repeats := fun _ _ => rfl

abbrev Input (L : Lattice d) := {w : X d → X d //
  ContDiff ℝ ∞ w ∧ periodic L w ∧ (∫ x, w x ∂periodMeasure L) = 0}

def inputCost (L : Lattice d) (w : Input L) := ∫ x, ‖sym (jac w.val x)‖^2 ∂periodMeasure L

theorem weak (w : Input L) : weakGradient (auxCell L) w.val (jac w.val) :=
  weakGradient_smooth _ (w.property.1.of_le (by simp)) w.property.2.1

theorem coord_bound (L : Lattice d) (i : Fin d) :
    L2Bound (periodMeasure L) (inputCost L) (fun w x => w.val x i) := by
  obtain ⟨s,hs,h⟩ := periodic_korn_poincare (auxCell L)
  refine ⟨2/s, by positivity, fun w => ?_⟩
  have hi := memLp_period_continuous L (contDiff_pi.mp w.property.1 i).continuous
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x, ‖w.val x‖^2 ∂periodMeasure L := by
      apply integral_mono hi.integrable_sq (integrable_period_continuous L
        (w.property.1.continuous.norm.pow 2))
      intro x
      apply sq_le_sq.mpr
      rw [← Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact norm_le_pi_norm _ i
    _ ≤ _ := by
      have ht : s * (∫ x, ‖w.val x‖^2 ∂periodMeasure L) ≤ 2 * inputCost L w :=
        h _ _ (weak w) w.property.2.2
      rw [div_mul_eq_mul_div, le_div_iff₀ hs,mul_comm]
      exact ht

theorem entry_bound (L : Lattice d) (i j : Fin d) :
    L2Bound (periodMeasure L) (inputCost L) (fun w x => (sym (jac w.val x)).val (i,j)) := by
  refine ⟨1, zero_le_one, fun w => ?_⟩
  have hj : Continuous (fun x => sym (jac w.val x)) :=
    (symMap d).continuous.comp (continuous_jac (w.property.1.of_le (by simp)))
  have hi : MemLp (fun x => (sym (jac w.val x)).val (i,j)) 2 (periodMeasure L) :=
    memLp_period_continuous L ((coeff i j).continuous.comp hj)
  refine ⟨hi,?_⟩
  rw [one_mul]
  exact integral_mono hi.integrable_sq (integrable_period_continuous L (hj.norm.pow 2))
    (fun x => sq_le_sq.mpr ((entry_abs_le _ _ _).trans (le_abs_self _)))

theorem prod_jac {ζ : X d → ℝ} (hζ : ContDiff ℝ ∞ ζ) {w : X d → X d}
    (hw : ContDiff ℝ ∞ w) (i j : Fin d) (x : X d) :
    jac (fun y => ζ y • w y) x i j =
      ζ x * jac w x i j + partialX j ζ x * w x i := by
  have hv : ContDiff ℝ 1 (fun y => ζ y • w y) := (hζ.smul hw).of_le (by simp)
  rw [jac_entry hv, jac_entry (hw.of_le (by simp))]
  change partialX j (fun y => ζ y * w y i) x =
    ζ x * partialX j (fun y => w y i) x + partialX j ζ x * w x i
  rw [partialX_mul hζ (contDiff_pi.mp hw i),mul_comm (w x i)]

theorem localized_bound (L : Lattice d) {ζ : X d → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Input L,
      (∫ x, ‖sym (jac (fun y => ζ y • w.val y) x)‖^2 ∂periodMeasure L) ≤ C * inputCost L w := by
  apply L2Bound.matrix (A := fun w : Input L => fun x => sym (jac (fun y => ζ y • w.val y) x))
  intro i j
  have h (a b : Fin d) := (coord_bound L a).mul_period (partialX_contDiff hζ b).continuous
  have h' := ((h i j).add (h j i)).mul_period
    (show Continuous (fun _ : X d => (1/2 : ℝ)) from continuous_const)
  have hb := ((entry_bound L i j).mul_period hζ.continuous).add h'
  convert hb using 1
  funext w x
  change (jac (fun y => ζ y • w.val y) x i j + jac (fun y => ζ y • w.val y) x j i)/2 =
    ζ x * ((jac w.val x i j + jac w.val x j i)/2) +
      (1/2)*(partialX j ζ x * w.val x i + partialX i ζ x * w.val x j)
  rw [prod_jac hζ w.property.1,prod_jac hζ w.property.1]
  ring

end StrainCutoff

open StrainCutoff in
theorem strain_cutoff (L : Lattice d) {K U : Set (X d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : X d → X d, ContDiff ℝ ∞ w → periodic L w →
      ∃ v : X d → X d, ContDiff ℝ ∞ v ∧ tsupport v ⊆ U ∧ HasCompactSupport v ∧
        Set.EqOn (fun x => sym (jac v x)) (fun x => sym (jac w x)) K ∧
        (∫ x, ‖sym (jac v x)‖^2 ∂periodMeasure L) ≤ C * (∫ x, ‖sym (jac w x)‖^2 ∂periodMeasure L) := by
  obtain ⟨ζ,hζ,hc,hsub,_,hone⟩ := smooth_cutoff hK hU hKU
  obtain ⟨C,hC,hb⟩ := localized_bound L hζ
  refine ⟨C+1,by positivity,fun w hs hp => ?_⟩
  let a := ∫ x, w x ∂(auxCell L).avg
  let u := fun x => w x - a
  have hu : ContDiff ℝ ∞ u := hs.sub contDiff_const
  have hper : periodic L u := fun n x => by unfold u; rw [hp n x]
  have hmean : (∫ x, u x ∂periodMeasure L) = 0 := by
    change (∫ x, w x - a ∂(auxCell L).avg) = 0
    have hi : Integrable w (auxCell L).avg := integrable_period_continuous L hs.continuous
    rw [integral_sub hi (integrable_const a)]
    simp [a]
  have hj : jac u = jac w := by
    funext x i j
    unfold jac u
    rw [((hs.differentiable (by simp) x).hasFDerivAt.sub_const a).fderiv]
  let v := fun x => ζ x • u x
  have hv : tsupport v ⊆ tsupport ζ := by
    apply closure_mono
    intro x hx
    exact fun hz => hx (by simp [v,hz])
  refine ⟨v,hζ.smul hu,hv.trans hsub,?_,?_,?_⟩
  · exact (show IsCompact (tsupport ζ) from hc).of_isClosed_subset (isClosed_tsupport _) hv
  · intro x hx
    have he : v =ᶠ[𝓝 x] u := by
      filter_upwards [hone x hx] with y hy
      simp [v,hy]
    have hv' : jac v x = jac u x := by unfold jac; rw [he.fderiv_eq]
    change sym (jac v x) = sym (jac w x)
    rw [hv',hj]
  · have he := hb ⟨u,hu,hper,hmean⟩
    change _ ≤ C * ∫ x, ‖sym (jac u x)‖^2 ∂periodMeasure L at he
    rw [hj] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith)
      (integral_nonneg fun _ => sq_nonneg _))

end Milton.Elastic
