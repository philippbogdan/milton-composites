import Milton.Common.LayerTrial
import Milton.Common.Periodic.Good

/-!
Transfer the cost of a comparison field to compatible trials without
assuming a bound on the interfacial area. The ellipticity constant is
fixed, and the error in the trial tends to zero on the chosen sequence.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8 MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {d : ℕ} {σ : Sign} {W : Density d} {h : ℝ}

theorem quad_perturb {A : Tensor d} (hp : psd A) (X Y : V d)
    (δ : ℝ) :
    δ * quad A Y ≤ δ * (1+δ) * quad A X + (1+δ) * quad A (X-Y) := by
  have hn := hp.2 ((1+δ) • X - Y)
  rw [quad_sub_vec hp.1, quad_smul_vec, v_inner_smul_left] at hn
  rw [quad_sub_vec hp.1]
  linarith

theorem Good.cost_perturb (hw : Good W h) (σ : Sign) (x : T d) (X Y : V d)
    {δ : ℝ} (hδ : 0 < δ) :
    W σ x Y ≤ (1+δ) * W σ x X + ((1+δ)*h/δ) * ‖X-Y‖^2 := by
  have hb := (hw.bound σ x (X-Y)).2
  obtain ⟨_,P,_,hp,hW⟩ := hw
  have ha : psd (pick (P x) σ) := by
    cases σ
    · exact pd_psd (hp x).1.1
    · exact pd_psd (hp x).1.2.1
  have hq := quad_perturb ha X Y δ
  simp only [hW] at hb ⊢
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+δ by linarith)
  field_simp
  linarith

theorem Good.integral_perturb (hw : Good W h) (σ : Sign) {u v : Wave d}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, W σ x (v x)) ≤ (1+δ) * (∫ x, W σ x (u x)) + ((1+δ)*h/δ) * waveErr u v := by
  have hsq : Integrable (fun x => ‖u x - v x‖^2) volume := wave_square_integrable (hu.sub hv)
  unfold waveErr
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hw.integrable σ hu).const_mul _) (hsq.const_mul _)]
  exact integral_mono (hw.integrable σ hv)
    (((hw.integrable σ hu).const_mul _).add (hsq.const_mul _))
    (fun x => hw.cost_perturb _ _ _ _ hδ)

theorem Good.cost_bounded (hw : Good W h) (σ : Sign)
    {u : Wave d} (hu : Continuous u) : ∃ C, ∀ x, ‖W σ x (u x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨h*C^2, fun x => ?_⟩
  have hl := hw.bound σ x (u x)
  have hn := (mul_nonneg (inv_pos.mpr hw.pos).le (sq_nonneg _)).trans hl.1
  rw [Real.norm_of_nonneg hn]
  exact hl.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hC x (Set.mem_univ _)) 2) hw.pos.le)

variable {F : V d} {w : ℕ → Density d} {P : ℕ → Pair d} {p : Pair d}

/-- A fixed sign and load may use its own sequence of fine trials.
The layout and the limiting effective pair have already been chosen. -/
theorem effective_le_of_approximable (hw : ∀ j, Good (w j) h)
    (he : ∀ j, effective (cube d) (w j) (P j)) (hp : Tendsto P atTop (𝓝 p))
    {u : ℕ → Wave d} {b : ℝ} (ha : Approximable σ F u)
    (hb : Tendsto (fun j => ∫ x, w j σ x (u j x)) atTop (𝓝 b)) :
    quad (pick p σ) F ≤ b := by
  have hh := (hw 0).pos
  have hq : Tendsto (fun j => quad (pick (P j) σ) F) atTop (𝓝 (quad (pick p σ) F)) :=
    ((continuous_quad F).comp (continuous_pick σ)).continuousAt.tendsto.comp hp
  have hδ (δ : ℝ) (hδ : 0 < δ) :
      quad (pick p σ) F ≤ (1+δ) * b + ((1+δ)*h) * δ := by
    have hT := ((tendsto_const_nhds (x := 1+δ)).mul hb).add
      (tendsto_const_nhds (x := ((1+δ)*h) * δ))
    refine le_of_tendsto_of_tendsto hq hT ?_
    filter_upwards [ha.2 (δ^2) (sq_pos_of_pos hδ)] with j hj
    obtain ⟨z,hz,herr⟩ := hj
    have h₁ : quad (pick (P j) σ) F ≤ ∫ x, w j σ x (z x) :=
      ((he j).2 σ F).1 ⟨z,hz,(hw j).integrable σ hz.memLp,rfl⟩
    refine h₁.trans (((hw j).integral_perturb σ (ha.1 j) hz.memLp hδ).trans ?_)
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left herr.le (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have hlim : Tendsto (fun δ : ℝ => (1+δ) * b + ((1+δ)*h) * δ)
      (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun δ : ℝ => (1+δ) * b + ((1+δ)*h) * δ) := by fun_prop
    simpa only [add_zero, one_mul, mul_zero] using (hc.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hδ)

theorem energy_le_pasted {k : Frequency d} (hk : k ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : SlabDensity d) (hl : LocalDensity d)
    {W Z : Density d} {h₁ h₂ : ℝ} (hW : Good W h₁) (hZ : Good Z h₂)
    {N : ℕ → ℕ} {s : ℕ → UnitAddCircle} {s₀ : UnitAddCircle}
    (hn : ∀ j, N j ≠ 0) (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 s₀))
    (hw : ∀ j, Good (layer W Z k t (s j) (N j)) h)
    (he : ∀ j, effective (cube d) (layer W Z k t (s j) (N j)) (P j))
    (hp : Tendsto P atTop (𝓝 p)) {G : V d}
    (hFG : symbol σ (frequency (cube d) k) (F-G))
    {u v : Wave d} (hu : trial (cube d) σ F u) (hv : trial (cube d) σ G v) :
    quad (pick p σ) (t • F + (1-t) • G) ≤
      t * (∫ x, W σ x (u x)) + (1-t) * (∫ x, Z σ x (v x)) := by
  refine effective_le_of_approximable hw he hp
    (approximate_pasted hc hl hk ht hn hN hs hFG hu hv) ?_
  obtain ⟨_, hbu⟩ := hW.cost_bounded σ hu.continuous
  obtain ⟨_, hbv⟩ := hZ.cost_bounded σ hv.continuous
  have htend := tendsto_integral_pasted hk ht (hW.integrable σ hu.memLp)
    (hZ.integrable σ hv.memLp) hbu hbv hn hN hs
  apply htend.congr'
  filter_upwards with j
  exact congrArg (fun f : T d → ℝ => ∫ x, f x)
    (layer_cost W Z k t (s j) (N j) σ u v).symm

end Milton.Bounds
