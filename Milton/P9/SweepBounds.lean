import Milton.P9.SweepSupport

/-!
# Uniform estimates for all translations of a sweep

After subtracting the center all nonzero terms can be estimated on a
single compact set. A common modulus of continuity there controls
the collar force when the two directions and amplitudes are close.
-/

noncomputable section
namespace Milton.P9.PressureSweep
open Milton.Elastic Set Metric

variable {d : ℕ} {p u : ℝ → ℝ} {w r B C ε δ : ℝ} {i : Fin d} {D : Taper w}

abbrev Param (d : ℕ) := X d × X d × ℝ

def window (d : ℕ) (w B : ℝ) : Set (Param d) :=
  closedBall 0 ((6*B+1)*w) ×ˢ closedBall 0 B ×ˢ Icc (-B) B

theorem compact_window (d : ℕ) (w B : ℝ) : IsCompact (window d w B) :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)

theorem in_window {y m : X d} {a : ℝ} (hy : ‖y‖ ≤ (6*B+1)*w)
    (hm : ‖m‖ ≤ B) (ha : |a| ≤ B) : (y,m,a) ∈ window d w B :=
  ⟨mem_closedBall_zero_iff.mpr hy,mem_closedBall_zero_iff.mpr hm,abs_le.mp ha⟩

theorem cont_beam (h : Profile p r) (i : Fin d) (hu : Continuous u) :
    Continuous (fun z : Param d => beam i p r u z.1 z.2.1 z.2.2) := by
  have hρ := density_cont h i (u := fun z : Param d => z.2.1)
    (v := fun z => z.1) (by fun_prop) (by fun_prop)
  have hsym : Continuous (fun z : Param d => sym (fun j k => z.2.1 j * z.2.1 k)) :=
    (Milton.P8.symMap d).continuous.comp
      (show Continuous (fun z : Param d => fun j k => z.2.1 j * z.2.1 k) by fun_prop)
  exact (hρ.mul (continuous_snd.snd.mul
    (hu.comp ((continuous_apply i).comp continuous_fst)))).smul hsym

theorem cont_load (h : Profile p r) (i : Fin d) (hu : Continuous u) :
    Continuous (fun z : Param d => density i p r z.2.1 z.1 * u (z.1 i)) :=
  (density_cont h i continuous_snd.fst continuous_fst).mul
    (hu.comp ((continuous_apply i).comp continuous_fst))

theorem cont_kick (h : Profile p r) (D : Taper w) (i : Fin d) :
    Continuous (fun z : Param d => kick i p r D z.1 z.2.1 z.2.2) :=
  (D.dc_smooth.continuous.comp ((continuous_apply i).comp continuous_fst)).smul
    (((density_cont h i continuous_snd.fst continuous_fst).mul continuous_snd.snd).smul
      continuous_snd.fst)

structure Estimates (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (D : Taper w) (B C : ℝ) : Prop where
  pos : 0 < C
  inside : ∀ (y m : X d) (a : ℝ), (y,m,a) ∈ window d w B →
    ‖beam i p r D.down y m a‖ ≤ C/2 ∧ ‖beam i p r D.up y m a‖ ≤ C/2 ∧
    |density i p r m y * D.lo (y i)| ≤ C ∧ |density i p r m y * D.hi (y i)| ≤ C

theorem estimates (h : Profile p r) (D : Taper w) (i : Fin d) (B : ℝ) :
    ∃ C, Estimates i p r D B C := by
  have hK := compact_window d w B
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (cont_beam h i D.down_smooth.continuous).continuousOn
  obtain ⟨F,hF⟩ := hK.exists_bound_of_continuousOn
    (cont_beam h i D.up_smooth.continuous).continuousOn
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    (cont_load h i D.lo_smooth.continuous).continuousOn
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn
    (cont_load h i D.hi_smooth.continuous).continuousOn
  refine ⟨2*(|A|+|F|+|L|+|U|+1),⟨by positivity,?_⟩⟩
  intro y m a hz
  have hl := hL (y,m,a) hz
  have hu := hU (y,m,a) hz
  rw [Real.norm_eq_abs] at hl hu
  refine ⟨(hA (y,m,a) hz).trans ?_,(hF (y,m,a) hz).trans ?_,hl.trans ?_,hu.trans ?_⟩ <;>
    linarith [le_abs_self A,le_abs_self F,le_abs_self L,le_abs_self U,
      abs_nonneg A,abs_nonneg F,abs_nonneg L,abs_nonneg U]

structure Close (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (D : Taper w) (B ε δ : ℝ) : Prop where
  pos : 0 < δ
  diff : ∀ (y m l : X d) (a b : ℝ), (y,m,a) ∈ window d w B → (y,l,b) ∈ window d w B →
    ‖m-l‖ ≤ δ → |a-b| ≤ δ → ‖kick i p r D y l b - kick i p r D y m a‖ ≤ ε

theorem close (h : Profile p r) (D : Taper w) (i : Fin d) (B : ℝ) (hε : 0 < ε) :
    ∃ δ, Close i p r D B ε δ := by
  have hu := (compact_window d w B).uniformContinuousOn_of_continuous
    (cont_kick h D i).continuousOn
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η/2,⟨by linarith,?_⟩⟩
  intro y m l a b hm hl h₁ h₂
  have ht : dist (y,m,a) (y,l,b) < η := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,dist_eq_norm]
    exact max_lt hη (max_lt (by linarith) (by linarith))
  have hb := hclose (y,m,a) hm (y,l,b) hl ht
  rw [dist_comm,dist_eq_norm] at hb
  exact hb.le

variable {m l : X d} {a b : ℝ}

theorem stress_bound (h : Profile p r) (hr : r ≤ w/16) (hB : 1 ≤ B)
    (e : Estimates i p r D B C) (o : X d) (hm : ‖m‖ ≤ B) (hl : ‖l‖ ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (x : X d) : ‖stress i p r D o m l a b x‖ ≤ C := by
  by_cases hx : stress i p r D o m l a b x = 0
  · rw [hx,norm_zero]
    exact e.pos.le
  have hy := slab_radius D.pos hB le_rfl le_rfl
    (stress_support h hr D i o hm hl a b (subset_tsupport _ hx))
  exact (norm_add_le _ _).trans
    ((add_le_add (e.inside _ _ _ (in_window hy hm ha)).1
      (e.inside _ _ _ (in_window hy hl hb)).2.1).trans (by rw [add_halves]))

theorem lower_bound (h : Profile p r) (hr : r ≤ w/16) (hB : 1 ≤ B)
    (e : Estimates i p r D B C) (o : X d) (hm : ‖m‖ ≤ B)
    (x : X d) : |load i p r D.lo o m x| ≤ C := by
  by_cases hx : load i p r D.lo o m x = 0
  · rw [hx,abs_zero]
    exact e.pos.le
  have hy := slab_radius D.pos hB le_rfl (by norm_num : (-3:ℝ) ≤ 6)
    (load_support h D.pos hr le_rfl (by norm_num) D.lo_mem i o hm (subset_tsupport _ hx))
  exact (e.inside _ _ 0 (in_window hy hm (by rw [abs_zero]; linarith))).2.2.1

theorem upper_bound (h : Profile p r) (hr : r ≤ w/16) (hB : 1 ≤ B)
    (e : Estimates i p r D B C) (o : X d) (hl : ‖l‖ ≤ B)
    (x : X d) : |load i p r D.hi o l x| ≤ C := by
  by_cases hx : load i p r D.hi o l x = 0
  · rw [hx,abs_zero]
    exact e.pos.le
  have hy := slab_radius D.pos hB (by norm_num : (-6:ℝ) ≤ 3) le_rfl
    (load_support h D.pos hr (by norm_num) le_rfl D.hi_mem i o hl (subset_tsupport _ hx))
  exact (e.inside _ _ 0 (in_window hy hl (by rw [abs_zero]; linarith))).2.2.2

theorem collar_bound (h : Profile p r) (hr : r ≤ w/16) (hB : 1 ≤ B) (hε : 0 < ε)
    (e : Close i p r D B ε δ) (o : X d) (hm : ‖m‖ ≤ B) (hl : ‖l‖ ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (h₁ : ‖m-l‖ ≤ δ) (h₂ : |a-b| ≤ δ)
    (x : X d) : ‖collar i p r D o m l a b x‖ ≤ ε := by
  by_cases hx : collar i p r D o m l a b x = 0
  · rw [hx,norm_zero]
    exact hε.le
  have hy := slab_radius D.pos hB (by norm_num : (-6:ℝ) ≤ -1/8) (by norm_num : (1/8:ℝ) ≤ 6)
    (collar_support h hr D i o hm hl a b (subset_tsupport _ hx))
  exact e.diff _ _ _ _ _ (in_window hy hm ha) (in_window hy hl hb) h₁ h₂

end Milton.P9.PressureSweep
