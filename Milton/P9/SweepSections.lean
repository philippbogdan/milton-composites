import Milton.P9.SweepTapers
import Milton.P9.Sweep
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaled sections and their moments

The section density is expressed relative to the common center. This
makes the later compactness estimates independent of the absolute
position. Absolute coordinates enter only in the moment formulas.
-/

noncomputable section
namespace Milton.P9.PressureSweep
open Milton.Elastic Milton.Elastic.Frame MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {p : ℝ → ℝ} {r : ℝ}

structure Profile (p : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ContDiff ℝ ∞ p
  supp : tsupport p ⊆ Ioo (-1:ℝ) 1
  mass : (∫ s, p s) = 1
  moment : (∫ s, s * p s) = 0

def scaled (p : ℝ → ℝ) (r t : ℝ) : ℝ := (1/r) * p (t/r)

namespace Profile
variable (h : Profile p r)
include h

theorem scaled_smooth : ContDiff ℝ ∞ (scaled p r) :=
  contDiff_const.mul (h.smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => t/r) by fun_prop))

theorem small {t : ℝ} (ht : scaled p r t ≠ 0) : |t| < r := by
  have hp : p (t/r) ≠ 0 := fun hz => ht (by rw [scaled,hz,mul_zero])
  have ha := abs_lt.mpr (h.supp (subset_tsupport _ hp))
  rwa [abs_div,abs_of_pos h.pos,div_lt_iff₀ h.pos,one_mul] at ha

theorem compact : HasCompactSupport (scaled p r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ ht => abs_le.mp (h.small ht).le) isClosed_Icc)

theorem scaled_mass : (∫ t, scaled p r t) = 1 := by
  unfold scaled
  rw [integral_const_mul, Measure.integral_comp_div, h.mass,abs_of_pos h.pos,
    smul_eq_mul,mul_one,div_mul_cancel₀ _ h.pos.ne']

theorem scaled_moment : (∫ t, t * scaled p r t) = 0 := by
  have he : (fun t => t * scaled p r t) = fun t => (t/r) * p (t/r) := by
    funext t
    unfold scaled
    ring
  rw [he, Measure.integral_comp_div (fun t => t * p t), h.moment,smul_zero]

end Profile

def trackLine (i : Fin d) (o m : X d) (s : ℝ) : X d := o + (s-o i) • m

theorem trackLine_smooth (i : Fin d) (o m : X d) : ContDiff ℝ ∞ (trackLine i o m) := by
  unfold trackLine
  fun_prop

theorem trackLine_deriv (i : Fin d) (o m : X d) (s : ℝ) :
    HasDerivAt (trackLine i o m) m s := by
  rw [hasDerivAt_pi]
  intro k
  simp only [trackLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simpa using ((((hasDerivAt_id' s).sub_const (o i)).mul_const (m k)).const_add (o k))

theorem trackLine_axis {i : Fin d} (o : X d) {m : X d} (hm : m i = 1) (s : ℝ) :
    trackLine i o m s i = s := by simp [trackLine,hm]

def density (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (m y : X d) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, scaled p r (y j - y i * m j)

variable {i : Fin d} {o m y x : X d}

theorem density_eq (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (o m x : X d) :
    density i p r m (x-o) = sectionDensity i (trackLine i o m) (fun _ => scaled p r) x := by
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  simp only [trackLine,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem density_smooth (h : Profile p r) (i : Fin d) (o m : X d) :
    ContDiff ℝ ∞ (fun x => density i p r m (x-o)) := by
  simp_rw [density_eq]
  exact sectionDensity_smooth i (trackLine_smooth i o m) (fun _ => h.scaled_smooth)

theorem density_cont {Z : Type} [TopologicalSpace Z] (h : Profile p r)
    (i : Fin d) {u v : Z → X d} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => density i p r (u z) (v z)) := by
  apply continuous_finsetProd
  intro j _
  exact h.scaled_smooth.continuous.comp
    (((continuous_apply j).comp hv).sub
      (((continuous_apply i).comp hv).mul ((continuous_apply j).comp hu)))

theorem density_small (h : Profile p r) (hy : density i p r m y ≠ 0)
    (j : Fin d) (hj : j ≠ i) : |y j - y i * m j| < r := by
  apply h.small
  exact fun hz => hy (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) hz)

def load (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (o m x : X d) : ℝ :=
  density i p r m (x-o) * u ((x-o) i)

theorem load_smooth (h : Profile p r) (i : Fin d) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (o m : X d) : ContDiff ℝ ∞ (load i p r u o m) :=
  (density_smooth h i o m).mul (hu.comp
    (show ContDiff ℝ ∞ (fun x : X d => (x-o) i) by fun_prop))

theorem line_integral {u : ℝ → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hm : (∫ t, u t) = 1) (hz : (∫ t, t * u t) = 0) (i j : Fin d) (o m : X d) :
    (∫ t, trackLine i o m t j * u (t - o i)) = o j := by
  let f := fun t => o j * u t + (t * u t) * m j
  have he : (fun t => trackLine i o m t j * u (t - o i)) = fun t => f (t - o i) := by
    funext t
    simp only [trackLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,f]
    ring
  have ha : Integrable (fun t => o j * u t) :=
    (hu.integrable_of_hasCompactSupport hc).const_mul _
  have hb : Integrable (fun t => t * u t * m j) :=
    ((continuous_id.mul hu).integrable_of_hasCompactSupport hc.mul_left).mul_const _
  rw [he,integral_sub_right_eq_self f]
  unfold f
  rw [integral_add ha hb,integral_const_mul,integral_mul_const,hm,hz,mul_one,zero_mul,add_zero]

theorem load_moments (h : Profile p r) {u : ℝ → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) (hu1 : (∫ t, u t) = 1) (hu0 : (∫ t, t * u t) = 0)
    (o : X d) (hm : m i = 1) :
    (∫ x, load i p r u o m x) = 1 ∧
      ∀ j, (∫ x, x j * load i p r u o m x) = o j := by
  have he := section_integral (p := fun _ => scaled p r)
    (trackLine_smooth i o m) (trackLine_axis o hm)
    (fun _ => h.scaled_smooth) (fun _ => h.compact)
    (fun _ => h.scaled_mass) (fun _ => h.scaled_moment)
    (q := fun t => u (t - o i)) (hu.comp (continuous_id.sub continuous_const))
    (hc.comp_homeomorph (Homeomorph.subRight (o i)))
  simp_rw [load,density_eq,Pi.sub_apply]
  exact ⟨he.1.trans ((integral_sub_right_eq_self u (o i)).trans hu1),fun j =>
    (he.2 j).trans (line_integral hu hc hu1 hu0 i j o m)⟩

end Milton.P9.PressureSweep
