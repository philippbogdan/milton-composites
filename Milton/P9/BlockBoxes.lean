import Milton.P9.BlockGeometry

/-!
Each pair of a prescribed and an ideal pressure fits in one translate
of a fixed convex box, strictly in the rim. The number of boxes at
one point is bounded by coloring the tangential indices modulo six.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set Metric

variable {d M : ℕ} {w : ℝ} {i : Fin d} {k : FaceTile M i} {x : X d} {s : Bool}

def width (w : ℝ) (i j : Fin d) : ℝ := if j = i then 25*w/8 else 1

def shape (w : ℝ) (i : Fin d) : Set (X d) :=
  {x | ∀ j, x j ∈ Ioo (-width w i j) (width w i j)}

theorem shape_open (w : ℝ) (i : Fin d) : IsOpen (shape w i) := by
  simp only [shape,ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)

theorem shape_convex (w : ℝ) (i : Fin d) : Convex ℝ (shape w i) := by
  intro x hx y hy a b ha hb hab j
  exact convex_Ioo _ _ (hx j) (hy j) ha hb hab

theorem shape_bounded (hw : w < 1/64) (i : Fin d) : Bornology.IsBounded (shape w i) := by
  refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : X d) 1)).subset ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have he : width w i j ≤ 1 := by unfold width; split <;> linarith
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (hx j)).le.trans he

theorem shape_nonempty (hw : 0 < w) (i : Fin d) : (shape w i).Nonempty := by
  refine ⟨0,fun j => ?_⟩
  have he : 0 < width w i j := by unfold width; split <;> positivity
  exact ⟨neg_neg_of_pos he,he⟩

def clip (w : ℝ) (l : Fin M) : ℝ :=
  min ((M:ℝ)-1-3*w/4) (max (1+3*w/4) ((l.val:ℝ)+1/2))

theorem clip_range (h : Size M w) (l : Fin M) :
    1+3*w/4 ≤ clip w l ∧ clip w l ≤ (M:ℝ)-1-3*w/4 := by
  exact ⟨le_min (by linarith [h.large,h.small]) (le_max_left _ _),min_le_left _ _⟩

theorem clip_near (h : Size M w) (l : Fin M) :
    (l.val:ℝ)-1 < clip w l ∧ clip w l < (l.val:ℝ)+2 := by
  constructor
  · exact lt_min (by linarith [h.small,index_le l]) (lt_max_of_lt_right (by linarith))
  · exact min_lt_of_right_lt (max_lt (by linarith [h.small,index_nonneg l]) (by linarith))

theorem clip_spot (h : Size M w) (l : Fin M) {r : ℝ}
    (hr : r ∈ Icc w ((M:ℝ)-w)) (hl : r ∈ Icc (l.val:ℝ) ((l.val:ℝ)+1+2*w)) :
    r-clip w l ∈ Ioo (-1) 1 := by
  constructor
  · have hu : clip w l < r+1 := by
      exact min_lt_of_right_lt (max_lt (by linarith [hr.1,h.pos]) (by linarith [hl.1]))
    linarith
  · have hd : r-1 < clip w l := by
      exact lt_min (by linarith [hr.2,h.pos]) (lt_max_of_lt_right (by linarith [hl.2,h.small]))
    linarith

def center (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i) : X d :=
  fun j => if h : j = i then depth M s (31*w/8) else clip w (k ⟨j,h⟩)

def box (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i) : Set (X d) :=
  {x | x - center w s i k ∈ shape w i}

theorem box_axial {x : X d} (hx : x ∈ box w s i k) :
    depth M s (x i) ∈ Ioo (3*w/4) (7*w) := by
  have hi := hx i
  simp only [center,width,dite_eq_left,ite_true,Pi.sub_apply,mem_Ioo] at hi
  cases s <;> simp [depth] at hi ⊢ <;> constructor <;> linarith

theorem box_lateral (hx : x ∈ box w s i k) (j : {j : Fin d // j ≠ i}) :
    x j - clip w (k j) ∈ Ioo (-1) 1 := by
  have hj := hx j.val
  simpa only [center,width,Pi.sub_apply,dite_eq_right j.property,ite_eq_right j.property] using hj

theorem spot_box (h : Size M w) : spot w s i k ⊆ box w s i k := by
  intro x hx j
  simp only [center,width,Pi.sub_apply]
  by_cases hj : j = i
  · subst j
    have hi := hx.2.1
    cases s <;> simp [depth] at hi ⊢ <;> constructor <;> linarith [h.pos]
  · simp only [dite_eq_right hj,ite_eq_right hj]
    exact clip_spot h _ (hx.1 j) (hx.2.2 ⟨j,hj⟩)

theorem box_bulk (h : Size M w) : box w s i k ⊆ bulk d M w := by
  intro x hx j
  by_cases hj : j = i
  · subst j
    have hi := box_axial hx
    cases s <;> simp [depth] at hi ⊢ <;> constructor <;> linarith [h.large,h.small]
  · have hc := clip_range h (k ⟨j,hj⟩)
    have hl := box_lateral hx ⟨j,hj⟩
    constructor <;> linarith [hl.1,hl.2,hc.1,hc.2]

theorem box_not_core (h : Size M w) (hx : x ∈ box w s i k) : x ∉ core d M w := by
  intro h'
  have hi := (box_axial hx).2
  cases s <;> simp [depth] at hi <;> linarith [h.pos,(h' i).1,(h' i).2]

def color (k : FaceTile M i) : Fin d → Fin 6 :=
  fun j => if h : j = i then 0 else ⟨(k ⟨j,h⟩).val % 6, Nat.mod_lt _ (by decide)⟩

theorem box_near (h : Size M w) (hx : x ∈ box w s i k) (j : {j : Fin d // j ≠ i}) :
    |x j - ((k j).val:ℝ)| < 3 := by
  have hc := clip_near h (k j)
  have hl := box_lateral hx j
  exact abs_lt.mpr ⟨by linarith [hc.1,hl.1],by linarith [hc.2,hl.2]⟩

theorem box_color (h : Size M w) {l : FaceTile M i}
    (hk : x ∈ box w s i k) (hl : x ∈ box w s i l) (he : color k = color l) : k = l := by
  funext j
  have hr : (k j).val % 6 = (l j).val % 6 := by
    have he' := congrArg Fin.val (congrFun he j)
    simpa only [color,dite_eq_right j.property] using he'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (box_near h hk j)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (box_near h hl j)
  have hu : (k j).val < (l j).val + 6 := by
    exact_mod_cast (show ((k j).val:ℝ) < ((l j).val:ℝ)+6 by linarith)
  have hv : (l j).val < (k j).val + 6 := by
    exact_mod_cast (show ((l j).val:ℝ) < ((k j).val:ℝ)+6 by linarith)
  exact Fin.ext (by omega)

end Milton.P9.Central
