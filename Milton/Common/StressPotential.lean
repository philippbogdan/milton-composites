import Milton.Common.L2Bound
import Milton.Common.StressLocalization
import Milton.Common.SmoothCutoff

/-!
# A bounded compact stress correction

The cutoff and its norm bound are chosen before the load. The local
stress equals its input on the prescribed compact set, with no loss of
equilibrium across the rim and exactly zero integral on physical space.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d}

namespace StressPotential

abbrev Input (L : Lattice d) := {A : Field d // SmoothEquilibrium L A}

def inputCost (L : Lattice d) (A : Input L) := ∫ x, ‖A.val x‖^2 ∂periodMeasure L

theorem inputCost_nonneg (A : Input L) : 0 ≤ inputCost L A :=
  integral_nonneg fun _ => sq_nonneg _

theorem entry_bound (L : Lattice d) (i j : Fin d) :
    L2Bound (periodMeasure L) (inputCost L) (fun A => entryFn A.val i j) := by
  refine ⟨1, zero_le_one, fun A => ?_⟩
  have he := memLp_period_continuous L (A.property.entry_smooth i j).continuous
  refine ⟨he, ?_⟩
  rw [one_mul]
  apply integral_mono he.integrable_sq
    (integrable_period_continuous L (A.property.smooth.continuous.norm.pow 2))
  intro x
  exact sq_le_sq.mpr ((entry_abs_le _ _ _).trans (le_abs_self _))

theorem first_bound (L : Lattice d) (i k j : Fin d) :
    L2Bound (periodMeasure L) (inputCost L) (fun A => first L A.val i k j) := by
  have he (r l : Fin d) := (entry_bound L r j).ray
    (fun A => A.property.entry_smooth r j) (fun A => A.property.entry_per r j) l
  exact (he i k).sub (he k i)

theorem second_bound (L : Lattice d) (i k j l : Fin d) :
    L2Bound (periodMeasure L) (inputCost L) (fun A => second L A.val i k j l) := by
  have he (r m : Fin d) := (first_bound L i k r).ray
    (fun A => first_smooth A.property i k r) (fun A => first_per A.property i k r) m
  exact (he j l).sub (he l j)

theorem localized_entry_bound (L : Lattice d) {ζ : Scalar d} (hζ : ContDiff ℝ ∞ ζ)
    (i j : Fin d) :
    L2Bound (periodMeasure L) (inputCost L)
      (fun A => entryFn (localized L ζ A.val) i j) := by
  have cross (r s : Fin d) : L2Bound (periodMeasure L) (inputCost L)
      (fun A x => ∑ k, partialX k ζ x * first L A.val r k s x) := by
    apply L2Bound.sum
    exact fun k _ => (first_bound L r k s).mul_period (partialX_contDiff hζ k).continuous
  have lastTerm : L2Bound (periodMeasure L) (inputCost L)
      (fun A x => ∑ k, ∑ l, partialX k (partialX l ζ) x * second L A.val i k j l x) := by
    apply L2Bound.sum
    intro k _
    apply L2Bound.sum
    intro l _
    exact (second_bound L i k j l).mul_period
      (partialX_contDiff (partialX_contDiff hζ l) k).continuous
  have full := ((((entry_bound L i j).mul_period hζ.continuous).add
    (cross i j)).add (cross j i)).add lastTerm
  convert full using 1
  funext A x
  exact localized_entry A.property hζ i j x

theorem localized_bound (L : Lattice d) {ζ : Scalar d} (hζ : ContDiff ℝ ∞ ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Field d, SmoothEquilibrium L A →
      (∫ x, ‖localized L ζ A x‖^2 ∂periodMeasure L) ≤
        C * ∫ x, ‖A x‖^2 ∂periodMeasure L := by
  obtain ⟨C,hC,h⟩ := L2Bound.matrix (A := fun a : Input L => localized L ζ a.val)
    (localized_entry_bound L hζ)
  refine ⟨C + 1, by positivity, fun A hA => (h ⟨A,hA⟩).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inputCost_nonneg ⟨A,hA⟩)

end StressPotential

open StressPotential in
theorem stress_cutoff (L : Lattice d) {K U : Set (X d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Field d, ContDiff ℝ ∞ y → periodic L y →
      (∫ x, y x ∂periodMeasure L) = 0 →
      (∀ x i, ∑ j, partialX j (fun x => (y x).val (i,j)) x = 0) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ U ∧ HasCompactSupport τ ∧
        Set.EqOn τ y K ∧ (∫ x, τ x) = 0 ∧
        (∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = 0) ∧
        (∫ x, ‖τ x‖ ^ 2 ∂periodMeasure L) ≤ C * (∫ x, ‖y x‖ ^ 2 ∂periodMeasure L) := by
  obtain ⟨ζ,hζ,hc,hsub,_,hone⟩ := smooth_cutoff hK hU hKU
  obtain ⟨C,hC,hb⟩ := localized_bound L hζ
  refine ⟨C,hC,fun y hs hp hm hd => ?_⟩
  have h : SmoothEquilibrium L y := ⟨hs,hp,hm,hd⟩
  exact ⟨localized L ζ y, localized_smooth h hζ, (localized_support _ _ _).trans hsub,
    localized_compact L hc y, fun x hx => localized_eq h hζ (hone x hx),
    localized_mean h hζ hc, localized_div h hζ, hb y h⟩

end Milton.Elastic
