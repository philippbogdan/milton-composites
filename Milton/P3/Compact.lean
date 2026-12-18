import Milton.P3.Perturbation

/-!
One sequence from simultaneous finite lists. A single dense set of
contrast-load pairs is used from the start. The uniform local estimate
is independent of which cell realizes the nth finite list.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6 TopologicalSpace
open scoped Topology Classical Milton.P6

abbrev GoodReading := {r : Reading // r.1 ∈ Ω}

private instance : Nonempty GoodReading :=
  ⟨⟨(1,0),Or.inl (show (0 : ℝ) < (1 : ℂ).re by simp)⟩⟩

private def tests (n : ℕ) : Finset Reading :=
  (Finset.range n).image fun k => (denseSeq GoodReading k).val

private theorem tests_ok (n : ℕ) (r : Reading) (hr : r ∈ tests n) : r.1 ∈ Ω := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  exact (denseSeq GoodReading k).property

private theorem joint_control {s : ℂ → ℂ} (hs : ContinuousOn s Ω)
    {r : Reading} (hr : r.1 ∈ Ω) (i : Fin 3) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 r, dist (goal s t i) (goal s r i) < δ ∧
      ∀ A : Set T, MeasurableSet A → dist (output A t i) (output A r i) < δ := by
  have hc : ContinuousAt (fun t : Reading => goal s t i) r :=
    ((hs.continuousAt (open_omega.mem_nhds hr)).comp continuous_fst.continuousAt).mul
      ((continuous_apply i).comp continuous_snd).continuousAt
  have hz : ∀ᶠ t in 𝓝 r, t.1 ∈ Ω :=
    (continuous_fst.tendsto r) (open_omega.mem_nhds hr)
  filter_upwards [Metric.tendsto_nhds.mp hc δ hδ, nearby hr hδ, hz] with t ht hb hz'
  refine ⟨ht,fun A ha => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h := hb A ha (solution ha hr r.2) (solution ha hz' t.2)
  exact (mean_change_le _ _ i).trans_lt ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt h)

/-- Approximation on a countable dense family implies local uniform
convergence, even as all the material sets and all the loads vary. -/
theorem local_of_dense {s : ℂ → ℂ} (hs : ContinuousOn s Ω)
    {A : ℕ → Set T} (ha : ∀ n, MeasurableSet (A n))
    {d : ℕ → GoodReading} (hd : DenseRange d)
    (h : ∀ k i, Tendsto (fun n => output (A n) (d k).val i) atTop
        (𝓝 (goal s (d k).val i))) (e : Vec) (i : Fin 3) :
    TendstoLocallyUniformlyOn (fun n z => output (A n) (z,e) i)
      (fun z => s z * e i) atTop Ω := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  let r : Reading := (z,e)
  let δ := ε / 5
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {t : Reading | dist (goal s t i) (goal s r i) < δ ∧
    ∀ B : Set T, MeasurableSet B → dist (output B t i) (output B r i) < δ}
  have hU : U ∈ 𝓝 r := joint_control hs (r := r) hz i hδ
  have hv : {v : GoodReading | v.val ∈ U} ∈ 𝓝 (⟨r,hz⟩ : GoodReading) :=
    (continuous_subtype_val.tendsto (⟨r,hz⟩ : GoodReading)) hU
  obtain ⟨k,hk⟩ := hd.mem_nhds hv
  have hk' : (d k).val ∈ U := hk
  have hw : {y : ℂ | (y,e) ∈ U} ∈ 𝓝[Ω] z :=
    nhdsWithin_le_nhds (((show Continuous (fun y : ℂ => (y,e)) by fun_prop).tendsto z) hU)
  refine ⟨_,hw,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h k i) δ hδ] with n hn
  intro y hy
  have hy' : (y,e) ∈ U := hy
  change dist (goal s (y,e) i) (output (A n) (y,e) i) < ε
  let a := goal s (y,e) i
  let b := goal s r i
  let c := goal s (d k).val i
  let u := output (A n) (d k).val i
  let v := output (A n) r i
  let w := output (A n) (y,e) i
  have h₁ : dist a b < δ := hy'.1
  have h₂ : dist b c < δ := by rw [dist_comm]; exact hk'.1
  have h₃ : dist c u < δ := by rw [dist_comm]; exact hn
  have h₄ : dist u v < δ := hk'.2 _ (ha n)
  have h₅ : dist v w < δ := by rw [dist_comm]; exact hy'.2 _ (ha n)
  change dist a w < ε
  unfold δ at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,dist_triangle a b w,dist_triangle b c w,
    dist_triangle c u w,dist_triangle u v w]

theorem finite_realizes {f : ℝ} {s : ℂ → ℂ} (hs : ContinuousOn s Ω)
    (h : FiniteFit f s) : Realizes f s := by
  choose A ha hf hfit using fun n => h (tests n) (tests_ok n)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have ht (k : ℕ) (i : Fin 3) :
      Tendsto (fun n => output (A n) (denseSeq GoodReading k).val i) atTop
        (𝓝 (goal s (denseSeq GoodReading k).val i)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop k,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hkn hn
    rw [dist_eq_norm]
    have hm : (denseSeq GoodReading k).val ∈ tests n :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩
    exact (hfit n _ hm i).trans hn
  refine ⟨A,fun n => ⟨ha n,hf n⟩,?_⟩
  intro e
  exact ⟨fun n z => electric (A n) z e, fun n z => current (A n) z e,
    fun n _ hz => solution (ha n) hz e,
    local_of_dense hs ha (denseRange_denseSeq GoodReading) ht e⟩

end Milton.P3
