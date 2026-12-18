import Milton.Common.Periodic.Measure
import Milton.Common.PeriodicKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A smooth periodic approximate identity. The height on the unit torus
is the sum of 1 − cos(2πxᵢ) and vanishes only at the identity. Smooth
cutoffs of successively smaller sublevel sets localize on any lattice
after pullback. Haar normalization is independent of the test field.
-/

noncomputable section
namespace Milton.Elastic.Mollify
open Filter MeasureTheory Set Topology
open scoped ContDiff

attribute [local instance] instMeasureSpaceUnitAddCircle

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

variable {d : ℕ}

scoped instance torusHaar : Measure.IsAddHaarMeasure (volume : Measure (Torus d)) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

scoped instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

def chord (x : UnitAddCircle) : ℝ := 1 - (fourier 1 x).re

theorem continuous_chord : Continuous chord :=
  continuous_const.sub (Complex.continuous_re.comp (fourier (T := 1) 1).continuous)

theorem chord_coe (x : ℝ) :
    chord x = 1 - Real.cos (2 * Real.pi * x) := by
  rw [chord, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1:ℤ) : ℂ) * (x:ℂ) / ((1:ℝ) : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I_re]

theorem chord_nonneg (x : UnitAddCircle) : 0 ≤ chord x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [chord_coe]
  exact sub_nonneg.mpr (Real.cos_le_one _)

theorem chord_eq_zero (x : UnitAddCircle) (h : chord x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [chord_coe] at h
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp h).symm
  refine (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,?_⟩
  have hp : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have : (n:ℝ) = y := mul_right_cancel₀ hp (hn.trans (mul_comm _ _))
  simpa using this

def height (x : Torus d) := ∑ i, chord (x i)

theorem continuous_height : Continuous (height (d := d)) :=
  continuous_finsetSum _ (fun i _ => continuous_chord.comp (continuous_apply i))

theorem height_pos {x : Torus d} (hx : x ≠ 0) : 0 < height x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  apply Finset.sum_pos' (fun j _ => chord_nonneg (x j))
  refine ⟨i,Finset.mem_univ _, lt_of_le_of_ne (chord_nonneg _) ?_⟩
  exact fun h => hi (chord_eq_zero _ h.symm)

theorem height_zero : height (0 : Torus d) = 0 := by
  have hc := chord_coe 0
  simp only [AddCircle.coe_zero, mul_zero, Real.cos_zero, sub_self] at hc
  simp [height, hc]

def cut (n : ℕ) (x : Torus d) := Real.smoothTransition (1 - n * height x)

theorem cut_continuous (n : ℕ) : Continuous (cut n : Torus d → ℝ) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub
    (continuous_const.mul continuous_height))

theorem cut_pos (n : ℕ) : 0 < ∫ x : Torus d, cut n x := by
  have hc := cut_continuous (d := d) n
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => Real.smoothTransition.nonneg _) ?_
  simp [cut,height_zero,Real.smoothTransition.one_of_one_le]

def kernel (n : ℕ) (x : Torus d) := cut n x / (∫ y : Torus d, cut n y)

theorem kernel_continuous (n : ℕ) : Continuous (kernel n : Torus d → ℝ) :=
  (cut_continuous n).div_const _

theorem kernel_nonneg (n : ℕ) (x : Torus d) : 0 ≤ kernel n x :=
  div_nonneg (Real.smoothTransition.nonneg _) (cut_pos _).le

theorem kernel_unit (n : ℕ) : (∫ x : Torus d, kernel n x) = 1 := by
  unfold kernel
  rw [integral_div]
  exact div_self (cut_pos _).ne'

theorem kernel_vanish {K : Set (Torus d)} (hK : IsCompact K) (hz : 0 ∉ K) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, kernel n x = 0 := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha,hm⟩ := hK.exists_isMinOn h continuous_height.continuousOn
  have hp : 0 < height a := height_pos (fun he => hz (he ▸ ha))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / height a))] with n hn x hx
  have hle : 1 ≤ (n:ℝ)*height x :=
    ((div_le_iff₀ hp).mp hn).trans (mul_le_mul_of_nonneg_left (hm hx) (Nat.cast_nonneg _))
  rw [kernel,cut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle),zero_div]

theorem reducePeriod_sub (L : Lattice d) (x y : X d) :
    reducePeriod L (x-y) = reducePeriod L x - reducePeriod L y := by
  funext i
  simp only [reducePeriod,map_sub,Pi.sub_apply,AddCircle.coe_sub]

theorem continuous_reducePeriod (L : Lattice d) : Continuous (reducePeriod L) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp L.symm.continuous)

theorem reducePeriod_periodic (L : Lattice d) : periodic L (reducePeriod L) := by
  intro n x
  rw [reducePeriod_add]
  suffices he : reducePeriod L (L (fun i => (n i : ℝ))) = 0 by rw [he,add_zero]
  funext i
  simp only [reducePeriod,L.symm_apply_apply,Pi.zero_apply]
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n i,by simp⟩

def physical (L : Lattice d) (n : ℕ) : X d → ℝ := kernel n ∘ reducePeriod L

theorem physical_periodic (L : Lattice d) (n : ℕ) : periodic L (physical L n) :=
  fun z x => congrArg (kernel n) (reducePeriod_periodic L z x)

theorem physical_smooth (L : Lattice d) (n : ℕ) : ContDiff ℝ ∞ (physical L n) := by
  have hh : ContDiff ℝ ∞ (fun x => height (reducePeriod L x)) := by
    simp only [height,reducePeriod,chord_coe]
    apply ContDiff.sum
    intro i _
    exact contDiff_const.sub (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).comp L.symm.contDiff)).cos
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul hh))).div_const _

theorem chord_neg (x : UnitAddCircle) : chord (-x) = chord x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change chord (-(y : UnitAddCircle)) = chord (y : UnitAddCircle)
  rw [← AddCircle.coe_neg, chord_coe, chord_coe, mul_neg, Real.cos_neg]

theorem kernel_neg (n : ℕ) (x : Torus d) : kernel n (-x) = kernel n x := by
  simp only [kernel,cut,height,Pi.neg_apply,chord_neg]

theorem kernel_unit_left (n : ℕ) (x : Torus d) : (∫ y, kernel n (x-y)) = 1 := by
  have he : (fun y => kernel n (x-y)) = fun y => kernel n (y-x) := by
    funext y
    rw [← kernel_neg n (x-y), neg_sub]
  rw [he, integral_sub_right_eq_self, kernel_unit]

theorem physical_unit (L : Lattice d) (n : ℕ) (x : X d) :
    (∫ z, physical L n (x-z) ∂periodMeasure L) = 1 := by
  rw [← integral_representative]
  simp only [physical,Function.comp_apply,reducePeriod_sub,reducePeriod_representative]
  exact kernel_unit_left n _

end Milton.Elastic.Mollify
