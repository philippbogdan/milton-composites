import Milton.P9.Cuts
import Milton.P9.BarInterior

/-!
# Three rigid pieces and two transverse bars in a sweep

The three-quarter end plateaus overlap their respective rigid pieces.
In each gap between pieces, any nonzero stress lies strictly inside
the corresponding bar. These assertions use only axial coordinates
and the transverse bounds on the two directions.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Set
variable {d : ℕ} {i : Fin d} {o m l : X d} {w B r : ℝ}
  {hr : 0 < r} {hm : m i = 1} {hl : l i = 1}

theorem shell_compact (i : Fin d) (o : X d) (w B : ℝ) :
    IsCompact (shell i o w B) := by
  let L := fun j => if j = i then 6*w else (6*B+1)*w
  have h : shell i o w B = Icc (o-L) (o+L) := by
    ext x
    constructor
    · rintro ⟨⟨hu,hv⟩,h⟩
      have hx (j : Fin d) : |x j - o j| ≤ L j := by
        by_cases hj : j = i
        · subst j
          rw [show L i = 6*w by simp [L]]
          exact abs_le.mpr ⟨by linarith, hv⟩
        · simpa [L,hj] using h j hj
      exact ⟨fun j => show o j - L j ≤ x j by linarith [(abs_le.mp (hx j)).1],
        fun j => show x j ≤ o j + L j by linarith [(abs_le.mp (hx j)).2]⟩
    · rintro ⟨hu,hv⟩
      have hx (j : Fin d) : |x j - o j| ≤ L j := by
        have ha : o j - L j ≤ x j := hu j
        have hb : x j ≤ o j + L j := hv j
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      obtain ⟨ha,hb⟩ := abs_le.mp (hx i)
      rw [show L i = 6*w by simp [L]] at ha hb
      exact ⟨⟨by linarith,hb⟩,fun j hj => by simpa [L,hj] using hx j⟩
  rw [h]
  exact isCompact_Icc

private theorem inside_bar (q : Bar d) (hw : 0 < w) (hB : 1 ≤ B)
    (hr' : q.r ≤ w/16) (h : ‖q.b‖ ≤ B) (s : ℝ) (hs : |s| = w/2)
    (hc : q.center = o + s • q.b) {z : X d} (hz : z ∈ barBox d) :
    q.point z ∈ shell q.i o w B ∧ q.point z q.i - o q.i = s + q.r * z q.i := by
  have he : q.point z q.i - o q.i = s + q.r * z q.i := by
    simp [Bar.point,hc,Bar.shear,q.normal]
    ring
  have hz' (j : Fin d) : |q.r * z j| ≤ q.r := by
    rw [abs_mul,abs_of_pos q.pos]
    exact mul_le_of_le_one_right q.pos.le (barBox_iff.mp hz j)
  have ht : |s + q.r * z q.i| ≤ w := by
    apply (abs_add_le _ _).trans
    rw [hs]
    linarith [hz' q.i]
  refine ⟨⟨?_,fun j hj => ?_⟩,he⟩
  · rw [he]
    exact ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
  · have hval : q.point z j - o j = q.r*z j + (s+q.r*z q.i)*q.b j := by
      simp [Bar.point,Bar.shear,hc,hj]
      ring
    have hb : |q.b j| ≤ B := (show |q.b j| ≤ ‖q.b‖ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm q.b j).trans h
    rw [hval]
    apply (abs_add_le _ _).trans
    rw [abs_mul (s+q.r*z q.i)]
    refine (add_le_add (hz' j) (mul_le_mul ht hb (abs_nonneg _) hw.le)).trans ?_
    nlinarith

theorem cuts (hw : 0 < w) (hB : 1 ≤ B) (hr' : r ≤ w/16)
    (h₁ : ‖m‖ ≤ B) (h₂ : ‖l‖ ≤ B) :
    Cuts i o w B r (lowerBar i o m hm w r hr) (upperBar i o l hl w r hr) := by
  let q := lowerBar i o m hm w r hr
  let q' := upperBar i o l hl w r hr
  have lo {z : X d} (hz : z ∈ barBox d) : q.point z ∈ shell i o w B ∧
      q.point z i - o i = -(w/2) + r*z i :=
    inside_bar q hw hB hr' h₁ (-(w/2)) (by rw [abs_neg,abs_of_pos (by positivity)])
      (by simp [q,lowerBar,sub_eq_add_neg]) hz
  have hi {z : X d} (hz : z ∈ barBox d) : q'.point z ∈ shell i o w B ∧
      q'.point z i - o i = w/2 + r*z i :=
    inside_bar q' hw hB hr' h₂ (w/2) (abs_of_pos (by positivity)) rfl hz
  have hb {z : X d} (hz : z ∈ barBox d) : -r ≤ r*z i ∧ r*z i ≤ r := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (barBox_iff.mp hz i)
  have low : ∀ x ∈ q.region, x ∈ shell i o w B ∧
      x i - o i ∈ Ioo (-(3/4)*w) (-(1/4)*w) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(lo hz).1,by rw [(lo hz).2]; constructor <;> linarith [(hb hz).1,(hb hz).2]⟩
  have high : ∀ x ∈ q'.region, x ∈ shell i o w B ∧
      x i - o i ∈ Ioo ((1/4)*w) ((3/4)*w) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hi hz).1,by rw [(hi hz).2]; constructor <;> linarith [(hb hz).1,(hb hz).2]⟩
  have hc := shell_compact i o w B
  have ht : Continuous (fun x : X d => x i - o i) := (continuous_apply i).sub continuous_const
  refine ⟨hc.inter_right (isClosed_le ht continuous_const),
    hc.inter_right (isClosed_le ht.abs continuous_const),
    hc.inter_right (isClosed_le continuous_const ht),?_,low,high,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    exact fun x hx hy => by linarith [(low x hx).2.2,(high x hy).2.1]
  · intro z hz h
    exact ⟨(lo hz).1,show q.point z i - o i ≤ _ from by
      rw [(lo hz).2]
      linarith [mul_le_mul_of_nonneg_left h hr.le]⟩
  · intro z hz h
    refine ⟨(lo hz).1,show |q.point z i - o i| ≤ w/2 - (3/4)*r from abs_le.mpr ?_⟩
    rw [(lo hz).2]
    constructor <;> linarith [(hb hz).2,mul_le_mul_of_nonneg_left h hr.le]
  · intro z hz h
    refine ⟨(hi hz).1,show |q'.point z i - o i| ≤ w/2 - (3/4)*r from abs_le.mpr ?_⟩
    rw [(hi hz).2]
    constructor <;> linarith [(hb hz).1,mul_le_mul_of_nonneg_left h hr.le]
  · intro z hz h
    exact ⟨(hi hz).1,show _ ≤ q'.point z i - o i from by
      rw [(hi hz).2]
      linarith [mul_le_mul_of_nonneg_left h hr.le]⟩

theorem Sweep.cutSupport {p : ℝ → ℝ} {C ε a b : ℝ} {σ : Field d}
    {P Q : X d → ℝ} {g : X d → X d}
    (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g)
    (hw : 0 < w) (hr' : r ≤ w/16) :
    CutSupport i o w B r (lowerBar i o m hm w r hr) (upperBar i o l hl w r hr) σ := by
  intro x hx
  have hs : x ∈ shell i o w B := h.stress_support (subset_tsupport σ hx)
  rcases le_or_gt (x i - o i) (-(w/2) - (3/4)*r) with ha|ha
  · exact Or.inl ⟨hs,ha⟩
  right
  rcases le_or_gt |x i - o i| (w/2 - (3/4)*r) with hb|hb
  · exact Or.inl ⟨hs,hb⟩
  right
  rcases le_or_gt (w/2 + (3/4)*r) (x i - o i) with hc|hc
  · exact Or.inl ⟨hs,hc⟩
  right
  have hm' : 0 < w/2 - (3/4)*r := by linarith only [hw,hr']
  have hne : x i - o i ≠ 0 := abs_pos.mp (hm'.trans hb)
  rcases lt_or_gt_of_ne hne with ht|ht
  · rw [abs_of_neg ht] at hb
    exact Or.inl (interior_subset (h.lower_strip x
      (abs_lt.mpr ⟨by linarith,by linarith⟩) hx))
  · rw [abs_of_pos ht] at hb
    exact Or.inr (interior_subset (h.upper_strip x
      (abs_lt.mpr ⟨by linarith,by linarith⟩) hx))

end Milton.P9
