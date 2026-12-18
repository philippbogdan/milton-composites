import Milton.P8.Korn
import Milton.P8.Representative

/-!
Closedness of the whole-cell space of compatible fluctuations.
Displacements are centered before passage to the limit. The estimates
control both their full gradients and their values in L². All terms in
the weak equations then pass to the limit by continuous linear maps.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

variable {d : ℕ} {c : Cell d}

theorem weakGradient_sub {w v : X d → X d} {G K : X d → Array₂ d}
    (h : weakGradient c w G) (k : weakGradient c v K) :
    weakGradient c (w-v) (G-K) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using weakGradient_add h (weakGradient_smul k (-1))

theorem weakGradient_center {w : X d → X d} {G : X d → Array₂ d} (h : weakGradient c w G) :
    ∃ v, weakGradient c v G ∧ (∫ x, v x ∂c.avg) = 0 := by
  let a := ∫ x, w x ∂c.avg
  have hs : ContDiff ℝ 1 (fun _ : X d => a) := contDiff_const
  have hp : periodic c.lattice (fun _ => a) := by intro _ _; rfl
  have hj : jac (fun _ => a) = 0 := by
    ext x i j
    simp [jac, fderiv_const_apply]
  have hk := weakGradient_smooth c hs hp
  rw [hj] at hk
  refine ⟨w - (fun _ => a), by simpa using weakGradient_sub h hk, ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (h.2.2.1.integrable (by norm_num)) (integrable_const _)]
  simp [a]

section Limit

variable {E U : Type} [NormedAddCommGroup E] [NormedAddCommGroup U]

theorem toLp_sq_eq (f : X d → E) (hf : MemLp f 2 c.avg) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂c.avg := by
  have he : ‖hf.toLp f‖ = ‖hf.norm.toLp (fun x => ‖f x‖)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable]
  rw [he, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.norm.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, sq]

theorem L2_dist_sq (u v : Lp E 2 c.avg) {f g : X d → E}
    (hu : ⇑u =ᵐ[c.avg] f) (hv : ⇑v =ᵐ[c.avg] g) :
    dist u v ^ 2 = ∫ x, ‖f x - g x‖^2 ∂c.avg := by
  have he : ⇑(u-v) =ᵐ[c.avg] f-g := by
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with x h hx hy
    rw [h, Pi.sub_apply, Pi.sub_apply, hx, hy]
  have hm := (memLp_congr_ae he).mp (Lp.memLp _)
  have hq : u-v = hm.toLp (f-g) := Lp.ext (he.trans hm.coeFn_toLp.symm)
  rw [dist_eq_norm, hq, toLp_sq_eq]
  rfl

theorem cauchy_of_sq_control {u : ℕ → E} {v : ℕ → U} {s : ℝ}
    (hs : 0 < s) (hu : CauchySeq u)
    (hc : ∀ i j, s * dist (v i) (v j) ^ 2 ≤ 2 * dist (u i) (u j) ^ 2) :
    CauchySeq v := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  have hp := div_pos (mul_pos hs (sq_pos_of_pos hε)) zero_lt_two
  obtain ⟨N,hN⟩ := hu _ (Real.sqrt_pos.mpr hp)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hb := (Real.lt_sqrt dist_nonneg).mp (hN i hi j hj)
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith [hc i j]

theorem L2_periodic_limit [CompleteSpace E] {u : ℕ → Lp E 2 c.avg} (hu : CauchySeq u) :
    ∃ (f : X d → E) (hf : MemLp f 2 c.avg), periodic c.lattice f ∧
      Tendsto u atTop (𝓝 (hf.toLp f)) := by
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨f,hp,hf⟩ := periodic_representative c (⇑b)
  have hm := (memLp_congr_ae hf).mpr (Lp.memLp b)
  have he : hm.toLp f = b := Lp.ext (hm.coeFn_toLp.trans hf)
  exact ⟨f,hm,hp,by rw [he]; exact hb⟩

end Limit

section Test

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_L2_coord (L : E →L[ℝ] ℝ) {φ : X d → ℝ}
    (hφ : MemLp φ 2 c.avg) {f : X d → E} (hf : MemLp f 2 c.avg) :
    ⟪L.compLpL 2 c.avg (hf.toLp f), hφ.toLp φ⟫_ℝ = ∫ x, L (f x) * φ x ∂c.avg := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,hφ.coeFn_toLp] with x h hx h'
  rw [h,hx,h',Real.inner_apply]

theorem tendsto_integral_L2_coord (L : E →L[ℝ] ℝ) {φ : X d → ℝ}
    (hφ : MemLp φ 2 c.avg) {f : X d → E} (hf : MemLp f 2 c.avg)
    {g : ℕ → X d → E} (hg : ∀ i, MemLp (g i) 2 c.avg)
    (h : Tendsto (fun i => (hg i).toLp (g i)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun i => ∫ x, L (g i x) * φ x ∂c.avg) atTop (𝓝 (∫ x, L (f x) * φ x ∂c.avg)) := by
  have ht := ((L.compLpL 2 c.avg).continuous.tendsto _).comp h
  have hb := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφ.toLp φ))
  simpa only [Function.comp_def, integral_L2_coord L hφ] using hb

end Test

theorem weakGradient_limit {w : X d → X d} {G : X d → Array₂ d}
    {v : ℕ → X d → X d} {K : ℕ → X d → Array₂ d}
    (h : ∀ i, weakGradient c (v i) (K i))
    (hp : periodic c.lattice w) (hq : periodic c.lattice G)
    (hw : MemLp w 2 c.avg) (hg : MemLp G 2 c.avg)
    (ht : Tendsto (fun i => (h i).2.2.1.toLp (v i)) atTop (𝓝 (hw.toLp w)))
    (hu : Tendsto (fun i => (h i).2.2.2.1.toLp (K i)) atTop (𝓝 (hg.toLp G))) :
    weakGradient c w G := by
  refine ⟨hp,hq,hw,hg,?_⟩
  intro φ hφ hφp i j
  let Q : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let P : Array₂ d →L[ℝ] ℝ := (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Array₂ d →L[ℝ] X d)
  have hd : MemLp (fun x => fderiv ℝ φ x (Pi.single j 1)) 2 c.avg :=
    memLp_continuous c ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h₁ := tendsto_integral_L2_coord P (memLp_continuous c hφ.continuous)
    hg (fun i => (h i).2.2.2.1) hu
  have h₂ := tendsto_integral_L2_coord Q hd hw (fun i => (h i).2.2.1) ht
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂.neg
    (Eventually.of_forall fun n => (h n).2.2.2.2 φ hφ hφp i j)

theorem sym_limit {u : ℕ → Lp (V d) 2 c.avg} {z : Lp (V d) 2 c.avg}
    {G : X d → Array₂ d} {K : ℕ → X d → Array₂ d}
    (hg : MemLp G 2 c.avg) (hk : ∀ i, MemLp (K i) 2 c.avg)
    (h : ∀ i, ⇑(u i) =ᵐ[c.avg] fun x => sym (K i x))
    (hu : Tendsto u atTop (𝓝 z))
    (ht : Tendsto (fun i => (hk i).toLp (K i)) atTop (𝓝 (hg.toLp G))) :
    ⇑z =ᵐ[c.avg] fun x => sym (G x) := by
  let T := (symMap d).compLpL 2 c.avg
  have he : z = T (hg.toLp G) := by
    refine tendsto_nhds_unique_of_eventuallyEq hu ((T.continuous.tendsto _).comp ht)
      (Eventually.of_forall fun i => ?_)
    apply Lp.ext
    filter_upwards [h i, (symMap d).coeFn_compLpL ((hk i).toLp _),
      (hk i).coeFn_toLp] with x hx hv hy
    change u i x = T ((hk i).toLp (K i)) x
    rw [hx]
    exact (hv.trans (congrArg (symMap d) hy)).symm
  rw [he]
  filter_upwards [(symMap d).coeFn_compLpL (hg.toLp G), hg.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (symMap d) hy)

theorem cauchy_full_gradients {u : ℕ → Lp (V d) 2 c.avg}
    {v : ℕ → X d → X d} {K : ℕ → X d → Array₂ d}
    (h : ∀ i, weakGradient c (v i) (K i))
    (hm : ∀ i, (∫ x, v i x ∂c.avg) = 0)
    (he : ∀ i, ⇑(u i) =ᵐ[c.avg] fun x => sym (K i x)) (hu : CauchySeq u) :
    CauchySeq (fun i => (h i).2.2.1.toLp (v i)) ∧
    CauchySeq (fun i => (h i).2.2.2.1.toLp (K i)) := by
  obtain ⟨s,hs,hp⟩ := periodic_korn_poincare c
  have hs' (i j : ℕ) :
      dist (u i) (u j)^2 = ∫ x, ‖sym ((K i - K j) x)‖^2 ∂c.avg := by
    rw [L2_dist_sq _ _ (he i) (he j)]
    apply integral_congr_ae
    filter_upwards with x
    change _ = ‖symMap d (K i x - K j x)‖^2
    rw [map_sub]
    rfl
  constructor
  · apply cauchy_of_sq_control hs hu
    intro i j
    have hm' : (∫ x, (v i - v j) x ∂c.avg) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub ((h i).2.2.1.integrable (by norm_num))
        ((h j).2.2.1.integrable (by norm_num)), hm, hm, sub_zero]
    rw [hs', L2_dist_sq _ _ (h i).2.2.1.coeFn_toLp (h j).2.2.1.coeFn_toLp]
    exact hp _ _ (weakGradient_sub (h i) (h j)) hm'
  · apply cauchy_of_sq_control zero_lt_one hu
    intro i j
    rw [one_mul, hs', L2_dist_sq _ _ (h i).2.2.2.1.coeFn_toLp (h j).2.2.2.1.coeFn_toLp]
    exact periodic_korn (weakGradient_sub (h i) (h j))

/-- Every L² limit of exact symmetric gradients is again an exact
symmetric gradient of a periodic H¹ displacement on the whole cell. -/
theorem closed_strain_fluctuations {u : ℕ → Lp (V d) 2 c.avg} {z : Lp (V d) 2 c.avg}
    (hu : Tendsto u atTop (𝓝 z))
    (h : ∀ i, ∃ w G, weakGradient c w G ∧ ⇑(u i) =ᵐ[c.avg] fun x => sym (G x)) :
    ∃ w G, weakGradient c w G ∧ ⇑z =ᵐ[c.avg] fun x => sym (G x) := by
  choose v K hh he using h
  choose a ha hm using fun i => weakGradient_center (hh i)
  obtain ⟨hc,hd⟩ := cauchy_full_gradients ha hm he hu.cauchySeq
  obtain ⟨w,hw,hp,hv⟩ := L2_periodic_limit hc
  obtain ⟨G,hg,hq,hk⟩ := L2_periodic_limit hd
  exact ⟨w,G,weakGradient_limit ha hp hq hw hg hv hk,
    sym_limit hg (fun i => (ha i).2.2.2.1) he hu hk⟩

end Milton.P8
