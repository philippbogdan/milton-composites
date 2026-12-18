import Milton.P8.PatchFacts
import Milton.P8.Work
import Milton.P8.Jump

/-!
An arbitrary unit normal is made a reciprocal coordinate by choosing
the period. Slab volumes are computed on the open cube. The actual
periodic scalar profile has no boundary convention in its integral.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {L : Lattice d} {n : X d} {t : ℝ}

private def rowMap (i : Fin d) (n : X d) : X d →ₗ[ℝ] X d where
  toFun x j := if j = i then ∑ k, n k * x k else x j
  map_add' := by
    intro x y
    ext j
    by_cases h : j = i <;> simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    ext j
    by_cases h : j = i
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · simp [h]

theorem reciprocal_lattice (hn : unitNormal n) :
    ∃ (L : Lattice d) (i : Fin d), ∀ x, L.symm x i = ∑ j, n j * x j := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    simp [unitNormal,h] at hn
  have hinj : Function.Injective (rowMap i n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he (j) (hj : j ≠ i) : x j = 0 := by
      simpa [rowMap,hj] using congrFun hx j
    have h : ∑ j, n j * x j = 0 := by simpa [rowMap] using congrFun hx i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [he j hj, mul_zero])] at h
    funext j
    by_cases hj : j = i
    · subst j
      exact (mul_eq_zero.mp h).resolve_left hi
    · exact he j hj
  let e := (LinearEquiv.ofBijective (rowMap i n) ⟨hinj,
    (LinearMap.injective_iff_surjective (f := rowMap i n)).mp hinj⟩).toContinuousLinearEquiv
  refine ⟨e.symm,i,fun x => ?_⟩
  change (rowMap i n) x i = _
  simp [rowMap]

def slabBox (i : Fin d) (a b : ℝ) : Set (X d) :=
  Set.pi Set.univ (fun j => if j = i then Ioo a b else Ioo 0 1)

def slabRegion (L : Lattice d) (i : Fin d) (a b : ℝ) : Set (X d) :=
  L '' slabBox i a b

theorem slabBox_mem {i : Fin d} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : X d} : x ∈ slabBox i a b ↔ x ∈ openCube d ∧ x i ∈ Ioo a b := by
  rw [slabBox, mem_pi, mem_openCube]
  constructor
  · intro hx
    have hi : x i ∈ Ioo a b := by simpa using hx i (mem_univ i)
    refine ⟨fun j => ?_,hi⟩
    by_cases hj : j = i
    · subst j
      exact ⟨ha.trans_lt hi.1,hi.2.trans_le hb⟩
    · simpa [hj] using hx j (mem_univ j)
  · rintro ⟨h,hi⟩ j _
    by_cases hj : j = i
    · simpa [hj] using hi
    · simpa [hj] using h j

theorem slabRegion_mem {i : Fin d} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : X d} : x ∈ slabRegion L i a b ↔
      x ∈ openPeriod L ∧ L.symm x i ∈ Ioo a b := by
  rw [slabRegion, mem_openPeriod, ← slabBox_mem ha hb]
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [L.symm_apply_apply] using hz
  · exact fun h => ⟨_,h,L.apply_symm_apply _⟩

theorem slabRegion_open (L : Lattice d) (i : Fin d) (a b : ℝ) :
    IsOpen (slabRegion L i a b) := by
  apply L.isOpenMap
  apply isOpen_set_pi Set.finite_univ
  intro j _
  split <;> exact isOpen_Ioo

theorem slabRegion_mass (L : Lattice d) (i : Fin d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (periodMeasure L).real (slabRegion L i a b) = b-a := by
  have hs : slabBox i a b ⊆ openCube d := fun _ h => ((slabBox_mem ha hb).mp h).1
  rw [measureReal_def, periodMeasure_openCube, Measure.map_apply L.continuous.measurable
      (slabRegion_open L i a b).measurableSet,
    slabRegion, preimage_image_eq _ L.injective, Measure.restrict_apply'
      (isOpen_openCube d).measurableSet, inter_eq_left.mpr hs,
    slabBox, volume_pi, Measure.pi_pi]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [hj])]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

def slabProfile (L : Lattice d) (i : Fin d) (t : ℝ) (x : X d) : ℝ :=
  (if Int.fract (L.symm x i) < t then 1 else 0) - t

theorem slabProfile_periodic (L : Lattice d) (i : Fin d) (t : ℝ) :
    periodic L (slabProfile L i t) := by
  intro k x
  simp [slabProfile, Int.fract_add_intCast]

theorem slabProfile_left {i : Fin d} (ht : t ≤ 1) {x : X d}
    (hx : x ∈ slabRegion L i 0 t) : slabProfile L i t x = 1-t := by
  obtain ⟨_,hp,hq⟩ := (slabRegion_mem le_rfl ht).mp hx
  rw [slabProfile, Int.fract_eq_self.mpr ⟨hp.le,hq.trans_le ht⟩, ite_eq_left hq]

theorem slabProfile_right {i : Fin d} (ht : 0 ≤ t) {x : X d}
    (hx : x ∈ slabRegion L i t 1) : slabProfile L i t x = -t := by
  obtain ⟨_,hp,hq⟩ := (slabRegion_mem ht le_rfl).mp hx
  rw [slabProfile, Int.fract_eq_self.mpr ⟨ht.trans hp.le,hq⟩,
    ite_eq_right hp.not_gt, zero_sub]

theorem slabProfile_ae (L : Lattice d) (i : Fin d) (ht : t ≤ 1) :
    slabProfile L i t =ᵐ[periodMeasure L]
      fun x => (slabRegion L i 0 t).indicator (fun _ => (1:ℝ)) x - t := by
  filter_upwards [ae_mem_openPeriod L] with x hx
  obtain ⟨hp,hq⟩ := mem_openCube.mp (mem_openPeriod.mp hx) i
  rw [slabProfile, Int.fract_eq_self.mpr ⟨hp.le,hq⟩]
  by_cases h : L.symm x i < t
  · rw [ite_eq_left h, indicator_of_mem ((slabRegion_mem le_rfl ht).mpr ⟨hx,hp,h⟩)]
  · have hc : x ∉ slabRegion L i 0 t :=
      fun he => h (((slabRegion_mem le_rfl ht).mp he).2.2)
    rw [ite_eq_right h, indicator_of_notMem hc]

theorem slabProfile_lp (c : Cell d) (i : Fin d) (ht : t ≤ 1) :
    MemLp (slabProfile c.lattice i t) 2 c.avg := by
  apply (memLp_congr_ae (μ := c.avg) (slabProfile_ae _ _ ht)).mpr
  exact ((memLp_const (1:ℝ)).indicator
    (slabRegion_open c.lattice i 0 t).measurableSet.nullMeasurableSet).sub (memLp_const t)

theorem slabProfile_mean (c : Cell d) (i : Fin d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ x, slabProfile c.lattice i t x ∂c.avg) = 0 := by
  have hm := (slabRegion_open c.lattice i 0 t).measurableSet
  have hi : Integrable (fun _ : X d => (1:ℝ)) c.avg := integrable_const _
  rw [integral_congr_ae (μ := c.avg) (slabProfile_ae _ _ ht1),
    integral_sub (hi.indicator hm) (integrable_const t), integral_indicator hm, setIntegral_const,
    integral_const, smul_eq_mul, mul_one]
  have hs : c.avg.real (slabRegion c.lattice i 0 t) = t := by
    simpa only [Cell.avg, sub_zero] using slabRegion_mass c.lattice i le_rfl ht ht1
  rw [hs]
  simp

end Milton.P8
