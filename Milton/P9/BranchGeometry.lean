import Milton.P9.Node

/-! Scaled child boxes, with separation even after a fixed widening
used in the smooth extension. -/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {x : X d}

theorem radius_pos (d : ℕ) : 0 < radius d := (radius_bounds d).1

theorem radius_half (d : ℕ) : radius d < 1/2 := (radius_bounds d).2

theorem radius_lt (d : ℕ) : radius d < 1 := (radius_half d).trans (by norm_num)

def widen (d : ℕ) := (1/2) / radius d

theorem widen_lt (d : ℕ) : 1 < widen d :=
  (one_lt_div (radius_pos d)).mpr (radius_half d)

theorem gain_pos (d : ℕ) : 0 < gain d := by
  have := radius_pos d
  unfold gain
  positivity

theorem child_count (i : Fin d) : Fintype.card (Child i) = 2^(d-1) := by
  unfold Child
  rw [Fintype.card_fun,Fintype.card_bool]
  have h : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    simp
  rw [h]

theorem in_box_iff {x : X d} : x ∈ barBox d ↔ ∀ j, |x j| ≤ 1 := by
  constructor
  · exact fun hx j => abs_le.mpr ⟨hx.1 j,hx.2 j⟩
  · exact fun h => ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩

theorem in_box_interior {x : X d} (h : ∀ j, |x j| < 1) : x ∈ interior (barBox d) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j, |y j| < 1 :=
    eventually_all.mpr fun j => ((continuous_apply j).abs.tendsto x).eventually_lt_const (h j)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he] with y hy
  exact in_box_iff.mpr fun j => (hy j).le

def get (a : Child i) (x : X d) : X d := (radius d)⁻¹ • (x - center a)

@[simp] theorem put_get (a : Child i) (x : X d) : put a (get a x) = x := by
  rw [put,get,smul_inv_smul₀ (radius_pos d).ne']
  abel

@[simp] theorem get_put (a : Child i) (x : X d) : get a (put a x) = x := by
  rw [get,put,add_sub_cancel_left,inv_smul_smul₀ (radius_pos d).ne']

@[simp] theorem center_axial (a : Child i) : center a i = 0 := by simp [center]

@[simp] theorem put_axial (a : Child i) (x : X d) : put a x i = radius d * x i := by
  simp [put]

@[simp] theorem get_axial (a : Child i) (x : X d) : get a x i = (radius d)⁻¹ * x i := by
  simp [get]

theorem smooth_put (a : Child i) : ContDiff ℝ ∞ (put a) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem smooth_get (a : Child i) : ContDiff ℝ ∞ (get a) :=
  (contDiff_id.sub contDiff_const).const_smul _

def homeo (a : Child i) : X d ≃ₜ X d where
  toFun := put a
  invFun := get a
  left_inv := get_put a
  right_inv := put_get a
  continuous_toFun := (smooth_put a).continuous
  continuous_invFun := (smooth_get a).continuous

theorem in_child (a : Child i) : x ∈ box a ↔ get a x ∈ barBox d := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [get_put]
  · exact fun h => ⟨get a x,h,put_get a x⟩

theorem center_le (a : Child i) (k : Fin d) : |center a k| ≤ 1/2 := by
  unfold center
  split_ifs <;> norm_num

theorem put_bound (a : Child i) (hx : x ∈ barBox d) (k : Fin d) : |put a x k| < 1 := by
  change |center a k + radius d * x k| < _
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_of_pos (radius_pos d)]
  exact (add_le_add (center_le a k) (mul_le_of_le_one_right (radius_pos d).le
    (in_box_iff.mp hx k))).trans_lt (by linarith only [radius_half d])

theorem box_inside (a : Child i) : box a ⊆ interior (barBox d) := by
  rintro _ ⟨x,hx,rfl⟩
  exact in_box_interior fun j => put_bound a hx j

theorem box_compact (a : Child i) : IsCompact (box a) :=
  (show IsCompact (barBox d) from isCompact_Icc).image (smooth_put a).continuous

private theorem different_centers {a b : Child i} (hne : b ≠ a) :
    ∃ k ≠ i, |center a k - center b k| = 1 := by
  obtain ⟨⟨k,hk⟩,he⟩ := Function.ne_iff.mp hne
  refine ⟨k,hk,?_⟩
  simp only [center,dite_eq_right hk]
  cases h₁ : a ⟨k,hk⟩ <;> cases h₂ : b ⟨k,hk⟩ <;> simp_all <;> norm_num

/-- Even the widened transverse cutoff about b misses a. -/
theorem separate {a b : Child i} (hne : b ≠ a) (hx : x ∈ box a) :
    ∃ k ≠ i, widen d < |get b x k| := by
  obtain ⟨k,hk,he⟩ := different_centers hne
  refine ⟨k,hk,?_⟩
  by_contra! hn
  have hs := in_box_iff.mp ((in_child a).mp hx) k
  have ha : |x k - center a k| ≤ radius d := by
    rw [get,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,
      abs_of_pos (inv_pos.mpr (radius_pos d)),inv_mul_le_iff₀ (radius_pos d),mul_one] at hs
    exact hs
  have hb : |x k - center b k| ≤ radius d * widen d := by
    rw [get,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,
      abs_of_pos (inv_pos.mpr (radius_pos d)),inv_mul_le_iff₀ (radius_pos d)] at hn
    exact hn
  have h := abs_sub_le (center a k) (x k) (center b k)
  rw [he,abs_sub_comm (center a k)] at h
  rw [widen,mul_div_cancel₀ _ (radius_pos d).ne'] at hb
  linarith only [h,ha,hb,radius_half d]

theorem disjoint_box : Pairwise (fun a b : Child i => Disjoint (box a) (box b)) := by
  intro a b hab
  refine disjoint_left.mpr fun x ha hb => ?_
  obtain ⟨k,_,hk⟩ := separate hab.symm ha
  exact (widen_lt d).not_ge
    (hk.le.trans (in_box_iff.mp ((in_child b).mp hb) k))

end Milton.P9.Branch
