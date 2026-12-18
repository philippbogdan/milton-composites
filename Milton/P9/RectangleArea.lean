import Milton.P9.Normalized
import Milton.P8.CubicalBoundary

/-! Uniform area estimates on rectangular pieces of a normalized joint.
No lower bound on any of the side lengths is needed. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

def slice (i : Fin d) (a : ℝ) := {x ∈ barBox d | x i = a}

private def face (i : Fin (d+1)) (a : ℝ) (x : X d) : X (d+1) :=
  Fin.insertNth (α := fun _ => ℝ) i a x

theorem slice_area (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (a : ℝ),
    Measure.hausdorffMeasure ((d:ℝ)-1) (slice i a) ≤ ENNReal.ofReal C := by
  cases d with
  | zero => exact ⟨1,one_pos,fun i => Fin.elim0 i⟩
  | succ d =>
    let C := volume.real (barBox d) + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
    refine ⟨C,hC,fun i a => ?_⟩
    have hsub : slice i a ⊆ face i a '' barBox d := by
      rintro x ⟨hx,he⟩
      refine ⟨i.removeNth x,⟨fun j => hx.1 (i.succAbove j),fun j => hx.2 (i.succAbove j)⟩,?_⟩
      rw [face,Fin.insertNth_removeNth,← he,Function.update_eq_self]
    have hl : LipschitzWith 1 (face i a) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg,Fin.forall_iff_succAbove i]
      constructor
      · simp [face]
      · intro j
        simpa only [face,Fin.insertNth_apply_succAbove] using dist_le_pi_dist x y j
    rw [Nat.cast_succ,add_sub_cancel_right]
    apply (measure_mono hsub).trans
    apply (hl.hausdorffMeasure_image_le (Nat.cast_nonneg d) _).trans
    have he := hausdorffMeasure_pi_real (ι := Fin d)
    rw [Fintype.card_fin] at he
    rw [he,ENNReal.coe_one,ENNReal.one_rpow,one_mul]
    have hf : volume (barBox d) ≠ ⊤ := (show IsCompact (barBox d) from isCompact_Icc).measure_lt_top.ne
    rw [← ofReal_measureReal hf]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

theorem measure_iUnion_const {ι : Type} [Fintype ι] (μ : Measure (X d)) (s : ι → Set (X d))
    {C : ℝ} (hc : 0 ≤ C) (hs : ∀ i, μ (s i) ≤ ENNReal.ofReal C) :
    μ (⋃ i, s i) ≤ ENNReal.ofReal (C * Fintype.card ι) := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum fun i _ => hs i).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc)]
  simp [nsmul_eq_mul,mul_comm]

private theorem front_rectangle (a b : X d) (hs : Icc a b ⊆ barBox d) :
    frontier (Icc a b) ⊆ ⋃ i, slice i (a i) ∪ slice i (b i) := by
  intro x hx
  have hx'' : x ∈ Icc a b := by rw [← isClosed_Icc.closure_eq]; exact hx.1
  by_contra hn
  have h (i : Fin d) : a i < x i ∧ x i < b i := by
    have h' : x ∉ slice i (a i) ∪ slice i (b i) :=
      fun hy => hn (mem_iUnion.mpr ⟨i,hy⟩)
    exact ⟨(hx''.1 i).lt_of_ne (fun he => h' (.inl ⟨hs hx'',he.symm⟩)),
      (hx''.2 i).lt_of_ne (fun he => h' (.inr ⟨hs hx'',he⟩))⟩
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ y in 𝓝 x, ∀ i, a i < y i ∧ y i < b i :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto x).eventually
      (Ioo_mem_nhds (h i).1 (h i).2)
  filter_upwards [he] with y hy
  exact ⟨fun i => (hy i).1.le,fun i => (hy i).2.le⟩

theorem rectangle_area (d : ℕ) (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ a b : X d,
    Icc a b ⊆ barBox d →
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (Icc a b)) ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := slice_area d
  refine ⟨(C+C)*d,by positivity,fun a b hs => ?_⟩
  apply (measure_mono (front_rectangle a b hs)).trans
  conv_rhs => rw [← Fintype.card_fin d]
  apply measure_iUnion_const _ _ (by positivity)
  intro i
  rw [ENNReal.ofReal_add hC.le hC.le]
  exact (measure_union_le _ _).trans (add_le_add (h i _) (h i _))

theorem rectangle_area_iUnion (d : ℕ) (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (a b : ι → X d),
      (∀ i, Icc (a i) (b i) ⊆ barBox d) →
      Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (⋃ i, Icc (a i) (b i))) ≤
        ENNReal.ofReal (C * Fintype.card ι) := by
  obtain ⟨C,hC,h⟩ := rectangle_area d hd
  refine ⟨C,hC,fun ι _ a b hs => ?_⟩
  have hsub : frontier (⋃ i, Icc (a i) (b i)) ⊆ ⋃ i, frontier (Icc (a i) (b i)) := by
    intro x hx
    have hc : IsClosed (⋃ i, Icc (a i) (b i)) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, Icc (a i) (b i) by
      rw [← hc.closure_eq]; exact hx.1)
    exact mem_iUnion.mpr ⟨i,subset_closure hi,fun h' =>
      hx.2 (interior_mono (subset_iUnion (fun i => Icc (a i) (b i)) i) h')⟩
  exact (measure_mono hsub).trans
    (measure_iUnion_const _ _ hC.le (fun i => h _ _ (hs i)))

end Milton.P9
