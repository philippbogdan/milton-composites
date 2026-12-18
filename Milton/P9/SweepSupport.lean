import Milton.P9.SweepLoads

/-! The slab bounds for the two beams, their end loads and their central
difference are independent of the absolute position of the piece. -/

noncomputable section
namespace Milton.P9.PressureSweep
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {i : Fin d} {p u : ℝ → ℝ} {w r B s t a b : ℝ}
  {o m l x : X d} {D : Taper w}

theorem slab_closed (i : Fin d) (o : X d) (w B s t : ℝ) :
    IsClosed (slab i o w B s t) := by
  rw [slab,ofPred_and]
  apply IsClosed.inter (isClosed_Icc.preimage ((continuous_apply i).sub continuous_const))
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply j).sub continuous_const).abs continuous_const

theorem slab_radius (hw : 0 < w) (hB : 1 ≤ B) (hs : -6 ≤ s) (ht : t ≤ 6)
    (hx : x ∈ slab i o w B s t) : ‖x-o‖ ≤ (6*B+1)*w := by
  have hb := mul_le_mul_of_nonneg_right hB hw.le
  apply (pi_norm_le_iff_of_nonneg (by nlinarith : 0 ≤ (6*B+1)*w)).mpr
  intro j
  rw [Real.norm_eq_abs,Pi.sub_apply]
  by_cases hj : j = i
  · subst j
    obtain ⟨hl,hu⟩ := hx.1
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_right hs hw.le]
    · linarith [mul_le_mul_of_nonneg_right ht hw.le]
  · exact hx.2 j hj

theorem slab_of_density (h : Profile p r) (hw : 0 < w) (hr : r ≤ w/16)
    (hm : ‖m‖ ≤ B) (hs : -6 ≤ s) (ht : t ≤ 6)
    (hx : (x-o) i ∈ Icc (s*w) (t*w)) (hy : density i p r m (x-o) ≠ 0) :
    x ∈ slab i o w B s t := by
  refine ⟨hx,fun j hj => ?_⟩
  have hmj : |m j| ≤ B := (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm m j).trans hm)
  have hab : |(x-o) i| ≤ 6*w := by
    obtain ⟨hl,hu⟩ := hx
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hs hw.le],
      by linarith [mul_le_mul_of_nonneg_right ht hw.le]⟩
  have hmul : |(x-o) i * m j| ≤ 6*w*B := by
    rw [abs_mul]
    exact mul_le_mul hab hmj (abs_nonneg _) (by positivity)
  change |(x-o) j| ≤ _
  calc
    _ = |((x-o) j - (x-o) i * m j) + (x-o) i * m j| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ (6*B+1)*w := by linarith [density_small h hy j hj]

theorem beam_ne (hx : beam i p r u (x-o) m a ≠ 0) :
    density i p r m (x-o) ≠ 0 ∧ u ((x-o) i) ≠ 0 := by
  constructor <;> intro he <;> exact hx (by simp only [beam,he,mul_zero,zero_mul,zero_smul])

theorem kick_ne (hx : kick i p r D (x-o) m a ≠ 0) :
    density i p r m (x-o) ≠ 0 ∧ D.dc ((x-o) i) ≠ 0 := by
  constructor <;> intro he <;> exact hx (by simp only [kick,he,zero_mul,zero_smul,smul_zero])

theorem stress_support (h : Profile p r) (hr : r ≤ w/16) (D : Taper w)
    (i : Fin d) (o : X d) (hm : ‖m‖ ≤ B) (hl : ‖l‖ ≤ B) (a b : ℝ) :
    tsupport (stress i p r D o m l a b) ⊆ slab i o w B (-6) 6 := by
  apply closure_minimal _ (slab_closed _ _ _ _ _ _)
  intro x hx
  change stress i p r D o m l a b x ≠ 0 at hx
  by_cases he : beam i p r D.down (x-o) m a = 0
  · rw [stress,he,zero_add] at hx
    obtain ⟨hρ,hu⟩ := beam_ne hx
    exact slab_of_density h D.pos hr hl le_rfl le_rfl (D.up_mem hu) hρ
  · obtain ⟨hρ,hu⟩ := beam_ne he
    exact slab_of_density h D.pos hr hm le_rfl le_rfl (D.down_mem hu) hρ

theorem collar_support (h : Profile p r) (hr : r ≤ w/16) (D : Taper w)
    (i : Fin d) (o : X d) (hm : ‖m‖ ≤ B) (hl : ‖l‖ ≤ B) (a b : ℝ) :
    tsupport (collar i p r D o m l a b) ⊆ slab i o w B (-1/8) (1/8) := by
  apply closure_minimal _ (slab_closed _ _ _ _ _ _)
  intro x hx
  change collar i p r D o m l a b x ≠ 0 at hx
  by_cases he : kick i p r D (x-o) m a = 0
  · rw [collar,he,sub_zero] at hx
    obtain ⟨hρ,hu⟩ := kick_ne hx
    exact slab_of_density h D.pos hr hl (by norm_num) (by norm_num) (D.dc_mem hu) hρ
  · obtain ⟨hρ,hu⟩ := kick_ne he
    exact slab_of_density h D.pos hr hm (by norm_num) (by norm_num) (D.dc_mem hu) hρ

theorem load_support (h : Profile p r) (hw : 0 < w) (hr : r ≤ w/16)
    (hs : -6 ≤ s) (ht : t ≤ 6) (hu : ∀ {z}, u z ≠ 0 → z ∈ Icc (s*w) (t*w))
    (i : Fin d) (o : X d) (hm : ‖m‖ ≤ B) :
    tsupport (load i p r u o m) ⊆ slab i o w B s t := by
  apply closure_minimal _ (slab_closed _ _ _ _ _ _)
  intro x hx
  change density i p r m (x-o) * u ((x-o) i) ≠ 0 at hx
  exact slab_of_density h hw hr hm hs ht (hu (right_ne_zero_of_mul hx)) (left_ne_zero_of_mul hx)

end Milton.P9.PressureSweep
