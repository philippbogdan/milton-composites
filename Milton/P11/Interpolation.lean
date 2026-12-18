import Milton.P11.Weight

/-! The cost of joining the six edge formulas to the interior remains
bounded independently of the strip width and the profile index. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

theorem partial_sum₂ {f g : X 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (x : X 2) :
    partialX i (partialX j (fun y => f y + g y)) x =
      partialX i (partialX j f) x + partialX i (partialX j g) x := by
  rw [show partialX j (fun y => f y + g y) = _
      from funext (partialX_add hf hg j)]
  exact partialX_add (partialX_contDiff hf _) (partialX_contDiff hg _) _ _

theorem partial_sub₂ {f g : X 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (x : X 2) :
    partialX i (partialX j (fun y => f y - g y)) x =
      partialX i (partialX j f) x - partialX i (partialX j g) x := by
  rw [show partialX j (fun y => f y - g y) = _
      from funext (partialX_sub hf hg j)]
  exact partialX_sub (partialX_contDiff hf _) (partialX_contDiff hg _) _ _

theorem partial_scale₂ (a : ℝ) {f : X 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 2) (x : X 2) :
    partialX i (partialX j (fun y => a * f y)) x =
      a * partialX i (partialX j f) x := by
  rw [show partialX j (fun y => a * f y) = _
      from funext (partial_const_mul a hf j)]
  exact partial_const_mul a (partialX_contDiff hf _) _ _

structure Joins (b C : ℝ) (g f : X 2 → ℝ) (z : X 2) : Prop where
  close : CloseAt b C g f z
  bound : BoundedAt C g z

variable {b C K : ℝ} {f g h w : X 2 → ℝ} {z : X 2}

theorem Joins.mono (hg : Joins b C g f z) (hb : Small b) (hle : C ≤ K) :
    Joins b K g f z := ⟨hg.close.mono hb hle,hg.bound.mono hle⟩

theorem Joins.local (hg : Joins b C g f z) (he : h =ᶠ[𝓝 z] g) :
    Joins b C h f z := ⟨hg.close.local he,hg.bound.local he⟩

private theorem scale_zero {a d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ C) :
    |a*d| ≤ C := by
  rw [abs_mul]
  exact (mul_le_mul ha hd (abs_nonneg _) zero_le_one).trans_eq (one_mul C)

private theorem scale_first {a d : ℝ} (hc : 0 ≤ C) (ha : |a| *b ≤ K)
    (hd : |d| ≤ C*b) : |d*a| ≤ C*K := by
  rw [abs_mul]
  calc
    _ ≤ C*b*|a| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = C*(|a| *b) := by ring
    _ ≤ C*K := mul_le_mul_of_nonneg_left ha hc

private theorem Joins.step (hb : Small b) (hc : 0 ≤ C) (hk : 1 ≤ K)
    (hw : ScalarBounds w b K z) (hg : Joins b C g f z) (hh : Joins b C h f z)
    (sw : ContDiff ℝ ∞ w) (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h) :
    Joins b (3*C+6*C*K) (fun x => h x + w x * (g x - h x)) f z := by
  have hc' : 0 ≤ C+C := by linarith
  have ck : 0 ≤ C*K := mul_nonneg hc (by linarith)
  have hd := hg.close.trans hh.close.symm
  have hp (i) : |partialX i (fun x => g x - h x) z| ≤ (C+C)*b := by
    rw [partialX_sub sg sh]
    exact hd.first i
  have hq (i j) : |partialX i (partialX j (fun x => g x - h x)) z| ≤ C+C := by
    rw [partial_sub₂ sg sh]
    exact (abs_sub _ _).trans (add_le_add (hg.bound i j) (hh.bound i j))
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add hh.close.value
      (scale_zero hw.1 hd.value)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro i
    rw [partialX_add sh (sw.mul (sg.sub sh)),partialX_mul sw (sg.sub sh),
      add_sub_right_comm]
    have he : |(g z - h z)*partialX i w z| ≤ (C+C)*b*K := by
      apply scale_first (mul_nonneg hc' hb.pos.le) (hw.2.1 i)
      simpa only [sq,mul_assoc] using hd.value
    refine (abs_add_le _ _).trans ((add_le_add (hh.close.first i)
      ((abs_add_le _ _).trans (add_le_add
        (scale_zero hw.1 (hp i)) he))).trans ?_)
    nlinarith [mul_nonneg ck hb.pos.le]
  · intro i j
    rw [partial_sum₂ sh (sw.mul (sg.sub sh)),partial_prod₂ sw (sg.sub sh)]
    have hl : |partialX j w z * partialX i (fun x => g x - h x) z| ≤ (C+C)*K := by
      rw [mul_comm]
      exact scale_first hc' (hw.2.1 j) (hp i)
    refine (abs_add_le _ _).trans ((add_le_add (hh.bound i j)
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (scale_zero hw.1 (hq i j))
        (scale_first hc' (hw.2.1 i) (hp j))))
        ((abs_add_le _ _).trans (add_le_add
          (scale_first hc' (hw.2.2 i j) hd.value)
          hl))))).trans ?_)
    linarith

theorem interpolate_bounds (hk : 1 ≤ K) (hφ : ∀ b, Small b →
    ∀ w e z, ScalarBounds (fade w b e) b K z) (hc : 0 ≤ C) (l : List Face) :
    ∃ M : ℝ, C ≤ M ∧ ∀ (b w : ℝ), Small b → ∀ (g : Face → X 2 → ℝ) (f : X 2 → ℝ),
      (∀ e, ContDiff ℝ ∞ (g e)) → ContDiff ℝ ∞ f → ∀ z, BoundedAt C f z →
      (∀ e, Near w b e z → Joins b C (g e) f z) →
      Joins b M (interpolate w b g f l) f z := by
  induction l with
  | nil =>
    exact ⟨C,le_rfl,fun b w hb g f _ _ z hf _ => ⟨CloseAt.refl f z hb hc,hf⟩⟩
  | cons e l ih =>
    obtain ⟨M,hM,h⟩ := ih
    have hm : 0 ≤ M := hc.trans hM
    have hle : M ≤ 3*M + 6*M*K := by nlinarith
    refine ⟨_,hM.trans hle,fun b w hb g f sg sf z hf hg => ?_⟩
    have hi := h b w hb g f sg sf z hf hg
    rw [interpolate]
    by_cases he : Near w b e z
    · exact Joins.step hb hm hk (hφ b hb w e z) ((hg e he).mono hb hM) hi
        (fade_smooth _ _ _) (sg e) (interpolate_smooth sg sf w b l)
    · apply (hi.mono hb hle).local
      filter_upwards [fade_zero hb he] with y hy
      simp [hy]

theorem blend_bounds (hc : 0 ≤ C) :
    ∃ M : ℝ, C ≤ M ∧ ∀ (b w : ℝ), Small b → ∀ (g : Face → X 2 → ℝ) (f : X 2 → ℝ),
      (∀ e, ContDiff ℝ ∞ (g e)) → ContDiff ℝ ∞ f → ∀ z, BoundedAt C f z →
      (∀ e, Near w b e z → Joins b C (g e) f z) →
      BoundedAt M (blend w b g f) z := by
  obtain ⟨K,hK,h⟩ := fade_bounds
  obtain ⟨M,hM,h'⟩ := interpolate_bounds hK h hc Finset.univ.toList
  exact ⟨M,hM,fun b w hb g f sg sf z hf hg => (h' b w hb g f sg sf z hf hg).bound⟩
end Milton.P11
