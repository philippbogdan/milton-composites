import Milton.Common.Certificates.Chord
import Milton.Common.CompactIntegral
import Milton.Common.HullCompact

/-!
# Chords joining a load to a compact bump

A nonzero chord term joins a point of the load support and a point of
the bump support. Its direction is confined to a fixed compact set for
all loads on the same bounded convex body.
-/

noncomputable section
namespace Milton.Elastic.Chord
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {f : X d → X d} {ρ : X d → ℝ}

structure Domain (d : ℕ) where
  U : Set (X d)
  openU : IsOpen U
  compact : IsCompact (closure U)
  convex : Convex ℝ U
  inhabited : U.Nonempty

namespace Domain
variable (D : Domain d)

def directions : Set (X d) := (fun p : X d × X d => p.1 - p.2) ''
  (closure D.U ×ˢ closure D.U)

theorem compact_directions : IsCompact D.directions :=
  (D.compact.prod D.compact).image (continuous_fst.sub continuous_snd)

def params := D.directions ×ˢ Icc (0 : ℝ) 1

theorem compact_params : IsCompact D.params :=
  D.compact_directions.prod isCompact_Icc

def refMeasure : Measure (X d × ℝ) :=
  (volume.restrict D.directions).prod (volume.restrict (Ioc (0 : ℝ) 1))

local instance param_interval_finite : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
  exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])

theorem finite_directions : IsFiniteMeasure (volume.restrict D.directions) :=
  isFiniteMeasure_restrict.mpr D.compact_directions.measure_lt_top.ne

instance finite_refMeasure : IsFiniteMeasure D.refMeasure := by
  let : IsFiniteMeasure (volume.restrict D.directions) := D.finite_directions
  unfold refMeasure
  infer_instance

theorem ae_params : ∀ᵐ p ∂D.refMeasure, p ∈ D.params :=
  ae_prod_mem_of_mem (ae_restrict_mem D.compact_directions.measurableSet)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht)

theorem compact_support {E : Type} [Zero E] {g : X d → E} (hg : tsupport g ⊆ D.U) :
    HasCompactSupport g :=
  D.compact.of_isClosed_subset (isClosed_tsupport _) (hg.trans subset_closure)

end Domain

theorem endpoints_in_support {z v : X d} {t : ℝ} (h : F f ρ z v t ≠ 0) :
    z + (1-t) • v ∈ tsupport f ∧ z - t • v ∈ tsupport ρ := by
  constructor
  · by_contra hm
    apply h
    have hzero : f (z + (1-t) • v) = 0 := image_eq_zero_of_notMem_tsupport hm
    simp [F, hzero]
  · by_contra hm
    apply h
    simp [F, partialX, fderiv_of_notMem_tsupport ℝ hm]

theorem direction_mem {D : Domain d} (hf : tsupport f ⊆ D.U)
    (hρ : tsupport ρ ⊆ D.U) {z v : X d} {t : ℝ} (h : F f ρ z v t ≠ 0) :
    v ∈ D.directions := by
  obtain ⟨h₁,h₂⟩ := endpoints_in_support h
  refine ⟨(z + (1-t) • v,z - t • v),
    ⟨subset_closure (hf h₁), subset_closure (hρ h₂)⟩, ?_⟩
  dsimp only
  module

def jointHull (f : X d → X d) (ρ : X d → ℝ) :=
  convexHull ℝ (tsupport f ∪ tsupport ρ)

theorem jointHull_compact (hf : HasCompactSupport f) (hρ : HasCompactSupport ρ) :
    IsCompact (jointHull f ρ) :=
  compact_convexHull (IsCompact.union hf hρ)

theorem jointHull_subset {D : Domain d} (hf : tsupport f ⊆ D.U)
    (hρ : tsupport ρ ⊆ D.U) : jointHull f ρ ⊆ D.U :=
  convexHull_min (union_subset hf hρ) D.convex

theorem chord_mem_hull {z v : X d} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : F f ρ z v t ≠ 0) : z ∈ jointHull f ρ := by
  obtain ⟨h₁,h₂⟩ := endpoints_in_support h
  have hu : z + (1-t) • v ∈ jointHull f ρ :=
    subset_convexHull ℝ _ (Or.inl h₁)
  have hv : z - t • v ∈ jointHull f ρ :=
    subset_convexHull ℝ _ (Or.inr h₂)
  have he : t • (z + (1-t) • v) + (1-t) • (z - t • v) = z := by module
  exact he ▸ (convex_convexHull ℝ _ hu hv ht.1 (sub_nonneg.mpr ht.2) (by ring))

end Milton.Elastic.Chord
