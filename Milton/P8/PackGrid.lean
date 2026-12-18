import Milton.P8.PatchMeasure
import Mathlib.Tactic.Linarith

/-!
A compact subset of an open part of a period can be covered by closed
cubes from one sufficiently fine grid. Their open interiors are disjoint.
The occupation estimate below uses the equality of the open and closed
cube volumes, so it needs no regularity of the boundary of the open set.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {L : Lattice d}

theorem period_probability (L : Lattice d) : IsProbabilityMeasure (periodMeasure L) where
  measure_univ := by
    rw [periodMeasure_openCube, Measure.map_apply L.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, volume_openCube]

attribute [local instance] period_probability

theorem share_sum {ι : Type*} [Fintype ι] (q : ι → Patch L)
    (hq : Pairwise fun i j => Disjoint (q i).region (q j).region) :
    (periodMeasure L).real (⋃ i, (q i).region) = ∑ i, (q i).share :=
  measureReal_iUnion_fintype hq fun i => (q i).isOpen_region.measurableSet

theorem share_sum_le_one {ι : Type*} [Fintype ι] (q : ι → Patch L)
    (hq : Pairwise fun i j => Disjoint (q i).region (q j).region) :
    ∑ i, (q i).share ≤ 1 := by
  rw [← share_sum q hq]
  exact measureReal_le_one

theorem Patch.share_closed (q : Patch L) :
    (periodMeasure L).real (q.place '' closedCube d) = q.share := by
  have hu : q.place '' closedCube d ⊆ openPeriod L := by
    rintro _ ⟨x, hx, rfl⟩
    exact q.inside x hx
  rw [periodMeasureReal_apply_of_subset hu, measureReal_def, q.volume_place,
    volume_closedCube, mul_one, ENNReal.toReal_ofReal (pow_nonneg q.side_pos.le d), q.share_eq]

private def gridKey (h : ℝ) (x : X d) : Fin d → ℤ :=
  fun i => ⌊x i / h⌋

private def gridCorner (h : ℝ) (k : Fin d → ℤ) : X d :=
  fun i => h * (k i : ℝ)

private theorem grid_index_unique {h : ℝ} (hh : 0 < h) (k : Fin d → ℤ)
    {x : X d} (hx : x ∈ openCube d) :
    gridKey h (gridCorner h k + h • x) = k := by
  ext i
  rw [mem_openCube] at hx
  change ⌊(h * (k i : ℝ) + h * x i) / h⌋ = k i
  rw [← mul_add, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast_add]
  exact add_eq_left.mpr (Int.floor_eq_zero_iff.mpr ⟨(hx i).1.le, (hx i).2⟩)

private theorem grid_covers {h : ℝ} (hh : 0 < h) (x : X d) :
    ∃ y ∈ closedCube d, gridCorner h (gridKey h x) + h • y = x := by
  refine ⟨fun i => Int.fract (x i / h), ?_, ?_⟩
  · exact ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  · ext i
    change h * (⌊x i / h⌋ : ℤ) + h * Int.fract (x i / h) = x i
    rw [← mul_add, Int.floor_add_fract, mul_div_cancel₀ _ hh.ne']

private theorem grid_diam {h : ℝ} (hh : 0 < h) (x : X d)
    {y : X d} (hy : y ∈ closedCube d) :
    dist (gridCorner h (gridKey h x) + h • y) x ≤ h := by
  obtain ⟨z, hz, hEq⟩ := grid_covers hh x
  rw [dist_eq_norm_sub, pi_norm_le_iff_of_nonneg hh.le]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have hxi := congrFun hEq i
  change gridCorner h (gridKey h x) i + h * z i = x i at hxi
  change |gridCorner h (gridKey h x) i + h * y i - x i| ≤ h
  have hy0 : 0 ≤ y i := hy.1 i
  have hz0 : 0 ≤ z i := hz.1 i
  have hy1 : y i ≤ 1 := hy.2 i
  have hz1 : z i ≤ 1 := hz.2 i
  rw [abs_le]
  constructor <;> nlinarith

private theorem grid_finite {K : Set (X d)} (hk : IsCompact K) {h : ℝ} (hh : 0 < h) :
    (gridKey h '' K).Finite := by
  obtain ⟨B, hB⟩ := hk.isBounded.exists_norm_le
  let t := Icc ⌊-B / h⌋ ⌊B / h⌋
  have he : {k : Fin d → ℤ | ∀ i, k i ∈ t}.Finite :=
    Set.Finite.pi' (fun _ => finite_Icc _ _)
  refine he.subset ?_
  rintro _ ⟨x, hx, rfl⟩ i
  have hi := (norm_le_pi_norm x i).trans (hB x hx)
  rw [Real.norm_eq_abs, abs_le] at hi
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hi.1 hh.le),
    Int.floor_mono (div_le_div_of_nonneg_right hi.2 hh.le)⟩

set_option maxHeartbeats 500000 in
private theorem pack_grid {U K : Set (X d)} (ho : IsOpen U) (hu : U ⊆ openPeriod L)
    (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∃ (n : ℕ) (q : Fin n → Patch L),
        (∀ i, (q i).side = h) ∧
        (∀ i, (q i).place '' closedCube d ⊆ U) ∧
        Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
        K ⊆ ⋃ i, (q i).place '' closedCube d := by
  obtain ⟨δ,hδ,hw⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => U) hk
    (fun _ => ho) (fun _ hx => mem_iUnion.mpr ⟨(), hku hx⟩)
  refine ⟨δ,hδ, ?_⟩
  intro h hh hsmall
  let keys := gridKey h '' K
  let _ : Fintype keys := (grid_finite hk hh).fintype
  let e := (Fintype.equivFin keys).symm
  have hc (k : keys) (x : X d) (hx : x ∈ closedCube d) :
      gridCorner h k + h • x ∈ U := by
    obtain ⟨z,hz,hkz⟩ := k.property
    obtain ⟨_,ht⟩ := hw z hz
    apply ht
    rw [mem_ball, ← hkz]
    exact (grid_diam hh z hx).trans_lt hsmall
  let q : Fin (Fintype.card keys) → Patch L := fun i =>
    ⟨gridCorner h (e i), h, hh, fun x hx => hu (hc (e i) x hx)⟩
  refine ⟨Fintype.card keys, q, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    exact hc (e i) x hx
  · intro i j hij
    rw [Set.disjoint_left]
    rintro a ⟨x,hx,h1⟩ ⟨y,hy,h2⟩
    apply hij
    apply e.injective
    apply Subtype.ext
    have hv : gridKey h a = (e i).val := by
      rw [← h1]
      exact grid_index_unique hh (e i).val hx
    have hw : gridKey h a = (e j).val := by
      rw [← h2]
      exact grid_index_unique hh (e j).val hy
    exact hv.symm.trans hw
  · intro x hx
    let k : keys := ⟨gridKey h x, x, hx, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective k
    obtain ⟨y, hy, hxy⟩ := grid_covers hh x
    refine mem_iUnion.mpr ⟨i, y, hy, ?_⟩
    change gridCorner h (e i) + h • y = x
    rw [hi]
    exact hxy

/-- Use arbitrarily small common side lengths, including on slanted periods. -/
theorem pack_fine (L : Lattice d) (U : Set (X d)) (ho : IsOpen U) (hu : U ⊆ openPeriod L)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∃ (n : ℕ) (q : Fin n → Patch L),
        (∀ i, (q i).side = h) ∧ (∀ i, (q i).place '' closedCube d ⊆ U) ∧
        Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
        (periodMeasure L).real U - ε < ∑ i, (q i).share := by
  obtain ⟨K,hku,hk,he'⟩ := ho.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top (periodMeasure L) _) (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨δ,hδ,hgrid⟩ := pack_grid ho hu hk hku
  refine ⟨δ,hδ, fun h hh hsmall => ?_⟩
  obtain ⟨n,q,hq,huq,hdis,hcover⟩ := hgrid h hh hsmall
  refine ⟨n,q,hq,huq,hdis,?_⟩
  have hm : (periodMeasure L).real (U \ K) < ε := ENNReal.toReal_lt_of_lt_ofReal he'
  rw [measureReal_sdiff hku hk.measurableSet] at hm
  calc
    _ < (periodMeasure L).real K := by linarith
    _ ≤ (periodMeasure L).real (⋃ i, (q i).place '' closedCube d) :=
      measureReal_mono hcover
    _ ≤ ∑ i, (periodMeasure L).real ((q i).place '' closedCube d) :=
      measureReal_iUnion_fintype_le _
    _ = _ := Finset.sum_congr rfl fun i _ => (q i).share_closed

theorem pack_open (_hd : dimOK d) (L : Lattice d) (U : Set (X d))
    (ho : IsOpen U) (hu : U ⊆ openPeriod L) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (q : Fin n → Patch L), (∀ i, (q i).region ⊆ U) ∧
      Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
      (periodMeasure L).real U - ε < ∑ i, (q i).share := by
  obtain ⟨δ,hδ,hgrid⟩ := pack_fine L U ho hu he
  obtain ⟨n,q,_,huq,hdis,hcover⟩ := hgrid (δ/2) (half_pos hδ) (half_lt_self hδ)
  exact ⟨n,q,fun i => (image_mono (openCube_subset d)).trans (huq i),hdis,hcover⟩

end Milton.P8
