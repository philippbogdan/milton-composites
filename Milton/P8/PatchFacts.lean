import Milton.P8.Patch

/-! Geometry of the open period and its internal cubes. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ContDiff ENNReal

variable {d : ℕ} {L : Lattice d}

theorem isCompact_closedCube (d : ℕ) : IsCompact (closedCube d) :=
  isCompact_Icc

theorem mem_openCube {x : X d} :
    x ∈ openCube d ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp [openCube, mem_pi]

theorem openCube_subset (d : ℕ) : openCube d ⊆ closedCube d := by
  intro x hx
  rw [mem_openCube] at hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

theorem isOpen_openCube (d : ℕ) : IsOpen (openCube d) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_openPeriod (L : Lattice d) : IsOpen (openPeriod L) :=
  L.isOpenMap _ (isOpen_openCube d)

theorem mem_openPeriod {x : X d} : x ∈ openPeriod L ↔ L.symm x ∈ openCube d := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [L.symm_apply_apply] using hx
  · intro hx
    exact ⟨_, hx, L.apply_symm_apply _⟩

theorem wrap_add (L : Lattice d) (n : Fin d → ℤ) (x : X d) :
    wrap L (x + L (fun i => ↑(n i))) = wrap L x := by
  simp [wrap, Int.fract_add_intCast]

theorem periodic_wrap (L : Lattice d) : periodic L (wrap L) :=
  wrap_add L

theorem wrap_eq_self {x : X d} (hx : x ∈ openPeriod L) : wrap L x = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_openCube] at hy
  unfold wrap
  rw [L.symm_apply_apply]
  exact congrArg L (funext fun i => Int.fract_eq_self.mpr ⟨(hy i).1.le, (hy i).2⟩)

theorem volume_openCube (d : ℕ) : volume (openCube d) = 1 := by
  rw [openCube, volume_pi, Measure.pi_pi]
  simp

theorem volume_closedCube (d : ℕ) : volume (closedCube d) = 1 := by
  simp [closedCube, Real.volume_Icc_pi]

theorem openCube_ae_closedCube (d : ℕ) : openCube d =ᵐ[volume] closedCube d := by
  exact ae_eq_of_subset_of_measure_ge (openCube_subset d)
    (by rw [volume_openCube, volume_closedCube])
    (isOpen_openCube d).measurableSet.nullMeasurableSet (by simp [volume_closedCube])

theorem periodMeasure_openCube (L : Lattice d) :
    periodMeasure L = Measure.map L (volume.restrict (openCube d)) := by
  rw [Measure.restrict_congr_set (openCube_ae_closedCube d)]
  rfl

theorem ae_mem_openPeriod (L : Lattice d) :
    ∀ᵐ x ∂periodMeasure L, x ∈ openPeriod L := by
  rw [periodMeasure_openCube]
  exact (ae_map_iff L.continuous.measurable.aemeasurable
    (isOpen_openPeriod L).measurableSet).mpr
      ((ae_restrict_mem (isOpen_openCube d).measurableSet).mono
        fun x hx => ⟨x, hx, rfl⟩)

namespace Patch

variable (q : Patch L)

theorem region_subset : q.region ⊆ openPeriod L := by
  rintro _ ⟨x, hx, rfl⟩
  exact q.inside x (openCube_subset d hx)

theorem mem_region {x : X d} : x ∈ q.region ↔ q.coord x ∈ openCube d := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [coord_place]
  · intro hx
    exact ⟨_, hx, q.place_coord _⟩

theorem contDiff_coord {n : ℕ∞ω} : ContDiff ℝ n q.coord :=
  (contDiff_id.sub contDiff_const).const_smul _

theorem contDiff_place {n : ℕ∞ω} : ContDiff ℝ n q.place :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem continuous_coord : Continuous q.coord := (q.contDiff_coord (n := 1)).continuous

theorem continuous_place : Continuous q.place := (q.contDiff_place (n := 1)).continuous

theorem isOpen_region : IsOpen q.region := by
  have he : q.region = q.coord ⁻¹' openCube d := by
    ext x
    exact q.mem_region
  rw [he]
  exact (isOpen_openCube d).preimage q.continuous_coord

end Patch

end Milton.P8
