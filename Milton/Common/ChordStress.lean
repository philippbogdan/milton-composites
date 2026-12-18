import Milton.Common.ChordDomain
import Milton.Common.DoubleCurl

/-!
# Smooth symmetric correction for a balanced load

A straight chord of vector v carries axial stress v ⊗ v. Taking row
divergence differentiates the chord integrand along v, exactly minus
the derivative in its segment parameter. At the endpoints this gives
M ∇ρ − f, so subtracting the integrated chord stress from Mρ solves the
prescribed divergence equation. The whole construction stays inside
the convex hull of the two supports.
-/

noncomputable section
namespace Milton.Elastic.Chord
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {f : X d → X d} {ρ : X d → ℝ}

def integrand (f : X d → X d) (ρ : X d → ℝ) (i j : Fin d) (p : X d × X d × ℝ) : ℝ :=
  p.2.1 i * p.2.1 j * F f ρ p.1 p.2.1 p.2.2

theorem integrand_smooth (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (i j : Fin d) : ContDiff ℝ ∞ (integrand f ρ i j) := by
  have ha : ContDiff ℝ ∞ (fun p : X d × X d × ℝ => p.1 + (1 - p.2.2) • p.2.1) := by
    fun_prop
  have hb : ContDiff ℝ ∞ (fun p : X d × X d × ℝ => p.1 - p.2.2 • p.2.1) := by
    fun_prop
  unfold integrand F
  apply ContDiff.mul
  · fun_prop
  · exact ContDiff.sum fun k _ => ((contDiff_pi.mp hf k).comp ha).mul
      ((partialX_contDiff hρ k).comp hb)

namespace Domain

variable (D : Domain d)

/-- Integrated axial stress in the family of chords. -/
def B (f : X d → X d) (ρ : X d → ℝ) (i j : Fin d) (z : X d) :=
  ∫ p, integrand f ρ i j (z,p) ∂D.refMeasure

theorem B_smooth (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (i j : Fin d) :
    ContDiff ℝ ∞ (D.B f ρ i j) :=
  smooth_compactIntegral D.compact_params D.ae_params (integrand_smooth hf hρ i j)

theorem B_symm (f : X d → X d) (ρ : X d → ℝ) (i j : Fin d) :
    D.B f ρ i j = D.B f ρ j i := by
  funext z
  unfold B
  apply integral_congr_ae
  filter_upwards with p
  unfold integrand
  rw [mul_comm (p.1 i)]

theorem B_zero {z : X d} (hz : z ∉ jointHull f ρ) (i j : Fin d) :
    D.B f ρ i j z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [D.ae_params] with p hp
  have h₀ : F f ρ z p.1 p.2 = 0 :=
    by_contra fun h => hz (chord_mem_hull hp.2 h)
  simp [integrand, h₀]

theorem div_B (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hsf : tsupport f ⊆ D.U) (hsρ : tsupport ρ ⊆ D.U)
    (hzero : (∫ x, f x) = 0) (hone : (∫ x, ρ x) = 1)
    (i : Fin d) (z : X d) :
    (∑ j, partialX j (D.B f ρ i j) z) =
      (∑ j, M f i j * partialX j ρ z) - f z i := by
  let g (j : Fin d) (p : X d × ℝ) :=
    partialX j (fun y => integrand f ρ i j (y,p)) z
  have hi (j : Fin d) : Integrable (g j) D.refMeasure :=
    integrable_of_compact_carrier D.compact_params D.ae_params
      (continuous_partialX_section (integrand_smooth hf hρ i j) j z)
  have he (j : Fin d) : partialX j (D.B f ρ i j) z =
      ∫ p, g j p ∂D.refMeasure :=
    partialX_compactIntegral D.compact_params D.ae_params (integrand_smooth hf hρ i j) j z
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  have hint := integrable_finsetSum Finset.univ (fun j _ => hi j)
  let : IsFiniteMeasure (volume.restrict D.directions) := D.finite_directions
  let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  unfold refMeasure at hint ⊢
  rw [integral_prod _ hint]
  have hs (v : X d) : (∫ t in Ioc (0 : ℝ) 1, ∑ j, g j (v,t)) =
      v i * F f ρ z v 0 - v i * F f ρ z v 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact div_integral hf hρ i z v
  simp_rw [hs]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact endpoints hf hρ (D.compact_support hsf) (D.compact_support hsρ) hzero hone i z
  · intro v hv
    have hv' (t : ℝ) : F f ρ z v t = 0 :=
      by_contra fun h => hv (direction_mem hsf hsρ h)
    simp [hv']

def correction (f : X d → X d) (ρ : X d → ℝ) : Field d :=
  fun z => sym (fun i j => M f i j * ρ z - D.B f ρ i j z)

theorem correction_entry (hm : ∀ i j, M f i j = M f j i) (ρ : X d → ℝ)
    (i j : Fin d) :
    entryFn (D.correction f ρ) i j = fun z => M f i j * ρ z - D.B f ρ i j z := by
  funext z
  change (M f i j * ρ z - D.B f ρ i j z + (M f j i * ρ z - D.B f ρ j i z))/2 = _
  rw [hm j i, D.B_symm f ρ j i]
  ring

theorem correction_smooth (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hm : ∀ i j, M f i j = M f j i) : ContDiff ℝ ∞ (D.correction f ρ) := by
  apply contDiff_of_entry
  intro i j
  rw [D.correction_entry hm]
  exact (contDiff_const.mul hρ).sub (D.B_smooth hf hρ i j)

theorem correction_support (hsf : tsupport f ⊆ D.U) (hsρ : tsupport ρ ⊆ D.U) :
    tsupport (D.correction f ρ) ⊆ D.U := by
  refine subset_trans ?_ (jointHull_subset hsf hsρ)
  have hk := jointHull_compact (D.compact_support hsf) (D.compact_support hsρ)
  refine closure_minimal ?_ hk.isClosed
  intro z hz
  by_contra he
  have hn : z ∉ tsupport ρ := fun h => he (subset_convexHull ℝ _ (Or.inr h))
  apply hz
  simp [correction, image_eq_zero_of_notMem_tsupport hn, D.B_zero he,
    show (fun (_ _ : Fin d) => (0 : ℝ)) = (0 : Array₂ d) from rfl, Milton.P8.sym_zero]

theorem correction_div (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hsf : tsupport f ⊆ D.U) (hsρ : tsupport ρ ⊆ D.U)
    (hzero : (∫ x, f x) = 0) (hone : (∫ x, ρ x) = 1)
    (hm : ∀ i j, M f i j = M f j i) (z : X d) (i : Fin d) :
    (∑ j, partialX j (entryFn (D.correction f ρ) i j) z) = f z i := by
  have he (j : Fin d) : partialX j (entryFn (D.correction f ρ) i j) z =
      M f i j * partialX j ρ z - partialX j (D.B f ρ i j) z := by
    rw [D.correction_entry hm, partialX_sub (contDiff_const.mul hρ) (D.B_smooth hf hρ i j),
        partialX_mul contDiff_const hρ, partialX_const]
    ring
  simp_rw [he, Finset.sum_sub_distrib, D.div_B hf hρ hsf hsρ hzero hone]
  ring

end Domain
end Milton.Elastic.Chord
