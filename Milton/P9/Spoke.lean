import Milton.Common.RoutePorts
import Milton.P9.Sweep

/-!
# End pieces for the spoke construction

A side has a fixed outer endpoint and a much smaller transverse slab.
The attached compact piece follows the reserved segment down to height
four times the width, then includes the whole prescribed end slab.
-/

noncomputable section
namespace Milton.P9.Spoke
open Milton.Elastic Set

variable {d : ℕ} {o x y : X d} {i : Fin d} {w B s t r : ℝ}

theorem slab_box (i : Fin d) (o : X d) (w B s t : ℝ) :
    slab i o w B s t =
      Icc (fun j => o j + (if j=i then s*w else -((6*B+1)*w)))
          (fun j => o j + (if j=i then t*w else (6*B+1)*w)) := by
  ext x
  constructor
  · rintro ⟨⟨hs,ht⟩,h⟩
    constructor <;> intro j
    · by_cases hj : j = i
      · subst j
        simp only [↓reduceIte]
        linarith
      simp only [hj,↓reduceIte]
      linarith [(abs_le.mp (h j hj)).1]
    · by_cases hj : j = i
      · subst j
        simp only [↓reduceIte]
        linarith
      simp only [hj,↓reduceIte]
      linarith [(abs_le.mp (h j hj)).2]
  rintro ⟨hl,hu⟩
  constructor
  · have ha := hl i
    have hb := hu i
    simp only [↓reduceIte] at ha hb
    constructor <;> linarith
  intro j hj
  have ha := hl j
  have hb := hu j
  simp only [hj,↓reduceIte] at ha hb
  rw [abs_le]
  constructor <;> linarith

theorem slab_compact (i : Fin d) (o : X d) (w B s t : ℝ) :
    IsCompact (slab i o w B s t) := by rw [slab_box]; exact isCompact_Icc

theorem slab_convex (i : Fin d) (o : X d) (w B s t : ℝ) :
    Convex ℝ (slab i o w B s t) := by rw [slab_box]; exact convex_Icc _ _

theorem slab_small (hw : 0 < w) (hB : 1 ≤ B) (h : (6*B+1)*w < r) (i : Fin d) (o : X d) :
    slab i o w B (-6) 6 ⊆ Metric.ball o r := by
  intro x hx
  rw [Metric.mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ?_ h
  have hb := mul_le_mul_of_nonneg_right hB hw.le
  apply (pi_norm_le_iff_of_nonneg (by nlinarith : 0 ≤ (6*B+1)*w)).mpr
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hj : j = i
  · subst j
    rw [abs_le]
    constructor <;> linarith [hx.1.1,hx.1.2]
  exact hx.2 j hj

def dir (i : Fin d) (u : Bool) : X d :=
  fun j => if j = i then (if u then 1 else -1) else 0

def tip (i : Fin d) (o : X d) (u : Bool) (r : ℝ) : X d := o + r • dir i u

def height (i : Fin d) (o : X d) (u : Bool) (x : X d) : ℝ :=
  if u then x i - o i else o i - x i

theorem height_center (i : Fin d) (o : X d) (u : Bool) : height i o u o = 0 := by
  simp [height]

theorem height_tip (i : Fin d) (o : X d) (u : Bool) (r : ℝ) :
    height i o u (tip i o u r) = r := by
  cases u <;> simp [height,tip,dir]

theorem height_ge {u : Bool} (hx : s ≤ height i o u x) (hy : s ≤ height i o u y)
    {z : X d} (hz : z ∈ segment ℝ x y) : s ≤ height i o u z := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hz
  have eq : height i o u (a • x + b • y) = a*height i o u x + b*height i o u y := by
    cases u <;> simp [height] <;> linarith [congrArg (fun c => c*o i) he]
  rw [eq]
  linarith [congrArg (fun c => c*s) he,mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb]

theorem height_conflict {u v : Bool} (hne : u ≠ v) (hx : 0 < height i o u x)
    (hy : 0 ≤ height i o v x) : False := by
  cases u <;> cases v <;> simp [height] at * <;> linarith

theorem tip_mem_ball (hr : 0 < r) (i : Fin d) (o : X d) (u : Bool) :
    tip i o u (r/2) ∈ Metric.ball o r := by
  rw [Metric.mem_ball, dist_eq_norm,tip,add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ (show r/2 < r by linarith)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
  intro j
  cases u <;> by_cases h : j = i <;> simp [dir,h,abs_of_pos hr] <;> positivity

theorem tip_mem_segment (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (i : Fin d) (o : X d) (u : Bool) :
    tip i o u s ∈ segment ℝ o (tip i o u r) := by
  rw [segment_eq_image']
  refine ⟨s/r,⟨div_nonneg hs hr.le,(div_le_one hr).mpr hsr⟩,?_⟩
  change o + (s/r) • (tip i o u r - o) = tip i o u s
  rw [tip,tip,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']

def box (i : Fin d) (o : X d) (w B : ℝ) (u : Bool) : Set (X d) :=
  if u then slab i o w B 3 6 else slab i o w B (-6) (-3)

theorem tip_box (hw : 0 < w) (hB : 1 ≤ B) (i : Fin d) (o : X d) (u : Bool) :
    tip i o u (4*w) ∈ box i o w B u := by
  have he : 0 ≤ (6*B+1)*w := mul_nonneg (by linarith) hw.le
  cases u <;> simp only [box,Bool.false_eq_true,↓reduceIte] <;> constructor
  · simp [tip,dir]; constructor <;> linarith
  · intro j hj; simpa [tip,dir,hj] using he
  · simp [tip,dir]; constructor <;> linarith
  · intro j hj; simpa [tip,dir,hj] using he

theorem box_subset (hw : 0 < w) (i : Fin d) (o : X d) (B : ℝ) (u : Bool) :
    box i o w B u ⊆ slab i o w B (-6) 6 := by
  intro x hx
  cases u <;> simp [box] at hx <;> exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,hx.2⟩

theorem box_height (hw : 0 < w) {u : Bool} (hx : x ∈ box i o w B u) :
    w ≤ height i o u x := by
  cases u <;> simp [box] at hx <;> simp [height] <;> linarith [hx.1.1,hx.1.2]

def leg (i : Fin d) (o : X d) (r : ℝ) (u : Bool) : Set (X d) :=
  segment ℝ o (tip i o u (r/2))

theorem leg_ball (hr : 0 < r) (i : Fin d) (o : X d) (u : Bool) :
    leg i o r u ⊆ Metric.ball o r :=
  (convex_ball o r).segment_subset (Metric.mem_ball_self hr) (tip_mem_ball hr _ _ _)

theorem leg_height (hr : 0 < r) {u : Bool} (hx : x ∈ leg i o r u) :
    0 ≤ height i o u x :=
  height_ge (height_center _ _ _).symm.le
    (by rw [height_tip]; positivity) hx

def piece (i : Fin d) (o : X d) (r w B : ℝ) (u : Bool) : Set (X d) :=
  segment ℝ (tip i o u (r/2)) (tip i o u (4*w)) ∪ box i o w B u

theorem piece_compact (i : Fin d) (o : X d) (r w B : ℝ) (u : Bool) :
    IsCompact (piece i o r w B u) := by
  refine (SegmentFamily.segment _ _).compact.union ?_
  unfold box
  split <;> exact slab_compact ..

theorem piece_connected (hw : 0 < w) (hB : 1 ≤ B) (i : Fin d) (o : X d) (r : ℝ) (u : Bool) :
    IsConnected (piece i o r w B u) := by
  have h := tip_box hw hB i o u
  have hb : Convex ℝ (box i o w B u) := by
    unfold box
    split <;> exact slab_convex ..
  have hs := (convex_segment (tip i o u (r/2)) (tip i o u (4*w)) (𝕜 := ℝ)).isConnected
    ⟨_,left_mem_segment _ _ _⟩
  exact hs.union ⟨_,right_mem_segment _ _ _,h⟩ (hb.isConnected ⟨_,h⟩)

theorem tip_piece (i : Fin d) (o : X d) (r w B : ℝ) (u : Bool) :
    tip i o u (r/2) ∈ piece i o r w B u := .inl (left_mem_segment _ _ _)

theorem piece_subset (hw : 0 < w) (hs : 4*w ≤ r/2) (i : Fin d) (o : X d) (B : ℝ) (u : Bool) :
    piece i o r w B u ⊆ leg i o r u ∪ slab i o w B (-6) 6 := by
  have ht : 0 < r/2 := by linarith
  exact union_subset_union ((convex_segment o _).segment_subset (right_mem_segment _ _ _)
    (tip_mem_segment ht (by positivity) hs i o u)) (box_subset hw i o B u)

theorem piece_height (hw : 0 < w) (hs : 4*w ≤ r/2) {u : Bool}
    (hx : x ∈ piece i o r w B u) : w ≤ height i o u x := by
  rcases hx with h|h
  · exact height_ge (by rw [height_tip]; linarith) (by rw [height_tip]; linarith) h
  exact box_height hw h

end Milton.P9.Spoke
