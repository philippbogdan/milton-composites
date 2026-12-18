import Milton.P9.BranchGeometry
import Milton.P9.RectangleArea

/-!
The fixed occupied set is the intersection of finite filled-leaf
approximants. Its boundary away from the central slice is already in
the boundary of a finite-depth piece. The cost of all of those pieces
is summable.
-/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {i : Fin d} {S : ℕ → Set (X d)} {U W : Set (X d)}
  {C : ℝ} {p : ℝ → ℝ} {σ : ℕ → Field d}

def spread (i : Fin d) (U : Set (X d)) := ⋃ a : Child i, put a '' U

def level (i : Fin d) (U : Set (X d)) : ℕ → Set (X d)
  | 0 => U
  | n+1 => spread i (level i U n)

def cover (i : Fin d) (S : ℕ → Set (X d)) (n : ℕ) : ℕ → Set (X d)
  | 0 => barBox d
  | k+1 => S n ∪ spread i (cover i S (n+1) k)

def joint (i : Fin d) (S : ℕ → Set (X d)) := ⋂ k, cover i S 0 k

theorem spread_mono (i : Fin d) (h : U ⊆ W) : spread i U ⊆ spread i W :=
  iUnion_mono fun _ => image_mono h

theorem spread_inside (i : Fin d) (h : U ⊆ barBox d) : spread i U ⊆ barBox d :=
  iUnion_subset fun a => (image_mono h).trans ((box_inside a).trans interior_subset)

theorem spread_compact (i : Fin d) (h : IsCompact U) : IsCompact (spread i U) :=
  isCompact_iUnion fun a => h.image (smooth_put a).continuous

theorem level_inside (i : Fin d) (h : U ⊆ barBox d) (n : ℕ) :
    level i U n ⊆ barBox d := by
  induction n with
  | zero => exact h
  | succ n ih => exact spread_inside i ih

theorem level_compact (i : Fin d) (h : IsCompact U) (n : ℕ) :
    IsCompact (level i U n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact spread_compact i ih

theorem shape_compact {i : Fin d} (h : JointSet i U) : IsCompact U :=
  (show IsCompact (barBox d) from isCompact_Icc).of_isClosed_subset h.closed h.inside

theorem cover_inside (h : ∀ n, JointSet i (S n)) (n k : ℕ) :
    cover i S n k ⊆ barBox d := by
  induction k generalizing n with
  | zero => exact Subset.rfl
  | succ k ih => exact union_subset (h n).inside (spread_inside i (ih _))

theorem cover_compact (h : ∀ n, JointSet i (S n)) (n k : ℕ) :
    IsCompact (cover i S n k) := by
  induction k generalizing n with
  | zero => exact (show IsCompact (barBox d) from isCompact_Icc)
  | succ k ih => exact (shape_compact (h n)).union (spread_compact i (ih _))

theorem joint_shape (h : ∀ n, JointSet i (S n)) : JointSet i (joint i S) := by
  refine ⟨isClosed_iInter fun k => (cover_compact h 0 k).isClosed,?_,?_⟩
  · exact iInter_subset (cover i S 0) 0
  · intro x hx k hk
    have hx' := mem_iInter.mp hx 1
    rw [cover,cover] at hx'
    rcases hx' with hx'|hx'
    · exact (h 0).lateral x hx' k hk
    obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hx'
    exact put_bound a hy k

theorem level_subset_cover (h : ∀ n, JointSet i (S n)) (j n k : ℕ) :
    level i (S (n+j)) j ⊆ cover i S n k := by
  induction j generalizing n k with
  | zero =>
    cases k with
    | zero => exact (h n).inside
    | succ k => exact subset_union_left
  | succ j ih =>
    cases k with
    | zero => exact level_inside i (h _).inside _
    | succ k =>
      have hx := ih (n+1) k
      rw [show n+1+j = n+(j+1) by omega] at hx
      exact (spread_mono i hx).trans subset_union_right

theorem level_subset_joint (h : ∀ n, JointSet i (S n)) (j : ℕ) :
    level i (S j) j ⊆ joint i S := by
  apply subset_iInter
  intro k
  simpa only [zero_add] using level_subset_cover h j 0 k

private theorem finite_level {k n : ℕ} {x : X d} (hx : x ∈ cover i S n k)
    (ha : radius d ^ k < |x i|) : ∃ j, x ∈ level i (S (n+j)) j := by
  induction k generalizing n x with
  | zero =>
    rw [pow_zero] at ha
    exact (ha.not_ge (in_box_iff.mp hx i)).elim
  | succ k ih =>
    rw [cover] at hx
    rcases hx with hx|hx
    · exact ⟨0,hx⟩
    obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hx
    rw [put_axial,abs_mul,abs_of_pos (radius_pos d),pow_succ'] at ha
    obtain ⟨j,hj⟩ := ih hy ((mul_lt_mul_iff_right₀ (radius_pos d)).mp ha)
    rw [show n+1+j = n+(j+1) by omega] at hj
    exact ⟨j+1,mem_iUnion.mpr ⟨a,y,hj,rfl⟩⟩

theorem frontier_subset (h : ∀ n, JointSet i (S n)) :
    frontier (joint i S) ⊆ slice i 0 ∪ ⋃ j, frontier (level i (S j) j) := by
  intro x hx
  have hj := joint_shape h
  have hmem : x ∈ joint i S := hj.closed.closure_eq ▸ hx.1
  by_cases hz : x i = 0
  · exact .inl ⟨hj.inside hmem,hz⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos d).le (radius_lt d)
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const (abs_pos.mpr hz)).exists
  obtain ⟨j,hu⟩ := finite_level (mem_iInter.mp hmem k) hk
  rw [zero_add] at hu
  exact .inr (mem_iUnion.mpr ⟨j,subset_closure hu,fun he =>
    hx.2 (interior_mono (level_subset_joint h j) he)⟩)

private theorem frontier_spread (i : Fin d) (hc : IsCompact U) :
    frontier (spread i U) ⊆ spread i (frontier U) := by
  intro x hx
  have hs := (spread_compact i hc).isClosed
  obtain ⟨a,ha⟩ := mem_iUnion.mp (show x ∈ spread i U by
    rw [← hs.closure_eq]; exact hx.1)
  apply mem_iUnion.mpr
  refine ⟨a,?_⟩
  change x ∈ (homeo a) '' frontier U
  rw [(homeo a).image_frontier]
  exact ⟨subset_closure ha,fun he =>
    hx.2 (interior_mono (subset_iUnion (fun a : Child i => put a '' U) a) he)⟩

def weight (d : ℕ) : ℝ := (2:ℝ)^(d-1) * radius d ^ (d-1)

theorem weight_pos (d : ℕ) : 0 < weight d := by
  have := radius_pos d
  unfold weight
  positivity

theorem weight_large (hd : 3 < d) : weight d = 2/3 := by
  have hn : (0:ℝ) < (d-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [weight,← mul_pow,radius,ite_eq_right (by omega),ite_eq_right hd.not_ge,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Real.rpow_mul_natCast (by norm_num),
    inv_mul_cancel₀ hn.ne',Real.rpow_one]

/-- Refining at four sevenths the rate of branching keeps both the
total surface area and the bending cost under control. -/
def generation (k : ℕ) := 4*k/7

theorem area_rate (k : ℕ) : (2:ℝ)^(generation k) ≤ (149/100:ℝ)^k := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ 0)).mp
  calc
    _ = (2:ℝ)^(generation k * 7) := (pow_mul ..).symm
    _ ≤ (2:ℝ)^(4*k) := pow_le_pow_right₀ one_le_two (Nat.div_mul_le_self _ _)
    _ = ((2:ℝ)^4)^k := pow_mul ..
    _ ≤ ((149/100:ℝ)^7)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 7 k]

theorem weight_small (hd : 2 ≤ d) : (149/100) * weight d < 1 := by
  rcases (by omega : d = 2 ∨ d = 3 ∨ 3 < d) with rfl|rfl|h
  · norm_num [weight,radius]
  · norm_num [weight,radius]
  · rw [weight_large h]
    norm_num

private theorem put_area (a : Child i)
    (h : Measure.hausdorffMeasure ((d:ℝ)-1) U ≤ ENNReal.ofReal C) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (put a '' U) ≤
      ENNReal.ofReal (radius d ^ (d-1) * C) := by
  have hd : 1 ≤ d := i.pos
  have hl : LipschitzWith ‖radius d‖₊ (put a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [put,put,dist_add_left,dist_smul₀]
    exact le_rfl
  have hd' : (0:ℝ) ≤ d - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hp : (‖radius d‖₊ : ℝ≥0∞) ^ ((d:ℝ)-1) = ENNReal.ofReal (radius d ^ (d-1)) := by
    have he : (d:ℝ)-1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd,Nat.cast_one]
    rw [ENNReal.coe_nnreal_eq,coe_nnNorm,Real.norm_eq_abs,abs_of_pos (radius_pos d),
      he,ENNReal.rpow_natCast,ENNReal.ofReal_pow (radius_pos d).le]
  apply (hl.hausdorffMeasure_image_le hd' U).trans
  rw [hp,ENNReal.ofReal_mul (pow_nonneg (radius_pos d).le _)]
  exact mul_le_mul_of_nonneg_left h zero_le

private theorem spread_area (i : Fin d) (hC : 0 ≤ C)
    (h : Measure.hausdorffMeasure ((d:ℝ)-1) U ≤ ENNReal.ofReal C) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (spread i U) ≤ ENNReal.ofReal (weight d * C) := by
  have hb := measure_iUnion_const (Measure.hausdorffMeasure ((d:ℝ)-1))
    (fun a : Child i => put a '' U) (mul_nonneg (pow_nonneg (radius_pos d).le _) hC)
    (fun a => put_area a h)
  rw [child_count,Nat.cast_pow,Nat.cast_ofNat,
    show radius d ^ (d-1) * C * (2:ℝ)^(d-1) = weight d * C from by unfold weight; ring] at hb
  exact hb

theorem level_area (i : Fin d) (hc : IsCompact U) (hC : 0 ≤ C)
    (h : Measure.hausdorffMeasure ((d:ℝ)-1) (frontier U) ≤ ENNReal.ofReal C) (k : ℕ) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (level i U k)) ≤
      ENNReal.ofReal (weight d ^ k * C) := by
  induction k with
  | zero => simpa only [level,pow_zero,one_mul] using h
  | succ k ih =>
    rw [level,pow_succ',mul_assoc]
    exact (measure_mono (frontier_spread i (level_compact i hc k))).trans
      (spread_area _ (mul_nonneg (pow_nonneg (weight_pos d).le _) hC) ih)

theorem joint_finite (hd : 2 ≤ d) (hC : 0 < C) (h : ∀ n, Node i p (generation n) C (S n) (σ n)) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (joint i S)) < ⊤ := by
  let μ : Measure (X d) := Measure.hausdorffMeasure ((d:ℝ)-1)
  obtain ⟨L,_,hl⟩ := slice_area d
  apply lt_of_le_of_lt (measure_mono (frontier_subset (fun n => (h n).shape)))
  apply measure_union_lt_top ((hl i 0).trans_lt ENNReal.ofReal_lt_top)
  apply lt_of_le_of_lt (measure_iUnion_le _)
  have hb (k : ℕ) : μ (frontier (level i (S k) k)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (149/100 * weight d) ^ k := by
    apply (level_area i (shape_compact (h k).shape) (by positivity) (h k).area k).trans
    rw [← ENNReal.ofReal_pow (mul_pos (by norm_num) (weight_pos d)).le,
      ← ENNReal.ofReal_mul hC.le,mul_pow]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ weight d ^ k * (C * (149/100:ℝ)^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (area_rate k) hC.le)
          (pow_nonneg (weight_pos d).le _)
      _ = _ := by ring
  apply (tsum_le_tsum hb).trans_lt
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have hq : ENNReal.ofReal (149/100 * weight d) < 1 := ENNReal.ofReal_lt_one.mpr (weight_small hd)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))

end Milton.P9.Branch
