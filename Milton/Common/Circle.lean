import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
An integer covering of a torus and every nonzero integer phase map
preserve normalized Haar measure.  The assertions below use the
normalization of the multivariate Fourier library.
-/

noncomputable section
namespace Milton.Bounds

open MeasureTheory Set Filter
open scoped ENNReal Topology
attribute [local instance] instMeasureSpaceUnitAddCircle

section General

variable {G H : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [T2Space H] {μ : Measure G} {ν : Measure H}
  [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem mp_compact_surjective (φ : G →+ H) (hc : Continuous φ)
    (hs : Function.Surjective φ) : MeasurePreserving φ μ ν := by
  have hp : Tendsto φ (cocompact G) (cocompact H) := by
    simp [cocompact_eq_bot]
  have : (μ.map φ).IsAddHaarMeasure := Measure.isAddHaarMeasure_map μ φ hc hs hp
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map φ) ν
  have hu := congrArg (fun ρ : Measure H => ρ univ) h
  simp only [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
    measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  refine ⟨hc.measurable, ?_⟩
  have hs1 : (μ.map φ).addHaarScalarFactor ν = 1 := ENNReal.coe_injective hu.symm
  rw [h, hs1, one_smul]

end General

variable {d : ℕ}

local instance circle_haar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

local instance circle_mass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

local instance torus_haar : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

/-- Physical phase in `ℝ/ℤ` associated to an integer mode. -/
def dotCircle (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : UnitAddCircle :=
  ∑ i, k i • x i

theorem continuous_dotCircle (k : Fin d → ℤ) : Continuous (dotCircle k) := by
  unfold dotCircle
  fun_prop

theorem mp_dotCircle {k : Fin d → ℤ} (hk : k ≠ 0) :
    MeasurePreserving (dotCircle k) volume volume := by
  let φ : UnitAddTorus (Fin d) →+ UnitAddCircle := {
    toFun := dotCircle k
    map_zero' := by simp [dotCircle]
    map_add' := by intro x y; simp [dotCircle, smul_add, Finset.sum_add_distrib] }
  apply mp_compact_surjective φ (continuous_dotCircle k)
  intro y
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  refine ⟨Pi.single i (DivisibleBy.div y (k i)), ?_⟩
  change (∑ j, k j • Pi.single i (DivisibleBy.div y (k i)) j) = y
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, DivisibleBy.div_cancel y hi]
  · exact fun j _ hji => by rw [Pi.single_eq_of_ne hji, smul_zero]
  · simp

theorem mp_nsmul {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) => n • x) volume volume := by
  let φ : UnitAddTorus (Fin d) →+ UnitAddTorus (Fin d) := {
    toFun := fun x => n • x
    map_zero' := smul_zero _
    map_add' := fun x y => smul_add _ x y }
  apply mp_compact_surjective φ (show Continuous (fun x : UnitAddTorus (Fin d) => n • x) by fun_prop)
  intro y
  refine ⟨fun i => DivisibleBy.div (y i) (n : ℤ), ?_⟩
  ext i
  change n • DivisibleBy.div (y i) (n : ℤ) = y i
  rw [← natCast_zsmul, DivisibleBy.div_cancel (y i) (Int.natCast_ne_zero.mpr hn)]

end Milton.Bounds
