import Milton.Defs.Elastic

/-!
Elementary whole-cell facts needed for the primal and dual variational
principles. The lattice may be arbitrary and the solid need only be null
measurable. All products use the full Frobenius metric.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}

instance avg_probability (c : Cell d) : IsProbabilityMeasure c.avg where
  measure_univ := by
    unfold Cell.avg periodMeasure
    rw [Measure.map_apply c.lattice.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp

section General

variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']

theorem memLp_continuous (c : Cell d) {f : X d → E} (hf : Continuous f) :
    MemLp f 2 c.avg := by
  unfold Cell.avg periodMeasure
  rw [memLp_map_measure_iff hf.aestronglyMeasurable c.lattice.continuous.measurable.aemeasurable]
  let K := Icc (0 : X d) (fun _ => (1 : ℝ))
  have hK : IsCompact K := isCompact_Icc
  have h := hf.comp c.lattice.continuous
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h.continuousOn
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound h.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx)


theorem memLp_clm [NormedSpace ℝ E] [NormedSpace ℝ E']
    {f : X d → E} (hf : MemLp f 2 c.avg) (L : E →L[ℝ] E') :
    MemLp (fun x => L (f x)) 2 c.avg := by
  refine (memLp_congr_ae ?_).mp (L.comp_memLp (hf.toLp f))
  exact hf.coeFn_toLp.mono (fun x hx => congrArg L hx)

theorem integrable_inner [InnerProductSpace ℝ E] {f g : X d → E}
    (hf : MemLp f 2 c.avg) (hg : MemLp g 2 c.avg) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) c.avg := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy]

end General

/-- The symmetric part as a continuous linear map on the full gradient. -/
def symMap (d : ℕ) : Array₂ d →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap {
    toFun := sym
    map_add' := by
      intro a b
      ext ⟨i,j⟩
      change (a i j + b i j + (a j i + b j i)) / 2 =
        (a i j + a j i) / 2 + (b i j + b j i) / 2
      ring
    map_smul' := by
      intro r a
      ext ⟨i,j⟩
      change (r * a i j + r * a j i) / 2 = r * ((a i j + a j i) / 2)
      ring }

theorem sym_add (a b : Array₂ d) : sym (a+b) = sym a + sym b :=
  map_add (symMap d) a b

theorem sym_smul (r : ℝ) (a : Array₂ d) : sym (r • a) = r • sym a :=
  map_smul (symMap d) r a

theorem sym_zero : sym (0 : Array₂ d) = 0 := map_zero (symMap d)

theorem memLp_sym {G : X d → Array₂ d} (hG : MemLp G 2 c.avg) :
    MemLp (fun x => sym (G x)) 2 c.avg :=
  memLp_clm hG (symMap d)

theorem memLp_coord {w : X d → X d} (hw : MemLp w 2 c.avg) (i : Fin d) :
    MemLp (fun x => w x i) 2 c.avg :=
  memLp_clm hw (ContinuousLinearMap.proj i)

theorem memLp_entry {G : X d → Array₂ d} (hG : MemLp G 2 c.avg) (i j : Fin d) :
    MemLp (fun x => G x i j) 2 c.avg :=
  memLp_coord (memLp_clm hG (ContinuousLinearMap.proj i)) j

variable {w v : X d → X d} {G K : X d → Array₂ d}

theorem weakGradient_mean (h : weakGradient c w G) : (∫ x, G x ∂c.avg) = 0 := by
  ext i j
  let L : Array₂ d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Array₂ d →L[ℝ] X d)
  change L (∫ x, G x ∂c.avg) = 0
  rw [← L.integral_comp_comm (h.2.2.2.1.integrable (by norm_num))]
  have h1 := h.2.2.2.2 (fun _ => 1) contDiff_const (by intro _ _; rfl) i j
  change (∫ x, G x i j ∂c.avg) = 0
  simpa [fderiv_const_apply] using h1

theorem weakGradient_zero (c : Cell d) : weakGradient c 0 0 := by
  refine ⟨by intro _ _; rfl, by intro _ _; rfl, memLp_const (0 : X d), memLp_const (0 : Array₂ d), ?_⟩
  intro φ hφ _ i j
  simp

theorem weakGradient_smul (h : weakGradient c w G) (r : ℝ) :
    weakGradient c (r • w) (r • G) := by
  refine ⟨fun n x => congrArg (r • ·) (h.1 n x),
    fun n x => congrArg (r • ·) (h.2.1 n x),
    h.2.2.1.const_smul r, h.2.2.2.1.const_smul r, ?_⟩
  intro φ hφ hp i j
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    h.2.2.2.2 φ hφ hp i j, mul_neg]

theorem weakGradient_add (h : weakGradient c w G) (k : weakGradient c v K) :
    weakGradient c (w+v) (G+K) := by
  refine ⟨fun n x => congrArg₂ (·+·) (h.1 n x) (k.1 n x),
    fun n x => congrArg₂ (·+·) (h.2.1 n x) (k.2.1 n x),
    h.2.2.1.add k.2.2.1, h.2.2.2.1.add k.2.2.2.1, ?_⟩
  intro φ hφ hp i j
  have hm := memLp_continuous c hφ.continuous
  have hd : MemLp (fun x => fderiv ℝ φ x (Pi.single j 1)) 2 c.avg :=
    memLp_continuous c ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  simp only [Pi.add_apply, add_mul]
  erw [integral_add ((memLp_entry h.2.2.2.1 i j).integrable_mul hm)
      ((memLp_entry k.2.2.2.1 i j).integrable_mul hm),
    integral_add ((memLp_coord h.2.2.1 i).integrable_mul hd)
      ((memLp_coord k.2.2.1 i).integrable_mul hd),
    h.2.2.2.2 φ hφ hp, k.2.2.2.2 φ hφ hp, neg_add]
  rfl

theorem atMean_const (c : Cell d) (F : V d) : atMean c F (fun _ => F) :=
  ⟨by intro _ _; rfl, memLp_const _, by simp⟩

theorem atMean_add (hz : atMean c F z) (hy : atMean c H y) :
    atMean c (F+H) (z+y) := by
  refine ⟨fun n x => congrArg₂ (·+·) (hz.1 n x) (hy.1 n x), hz.2.1.add hy.2.1, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hz.2.1.integrable (by norm_num)) (hy.2.1.integrable (by norm_num)),
    hz.2.2, hy.2.2]

theorem atMean_smul (hz : atMean c F z) (a : ℝ) : atMean c (a • F) (a • z) := by
  refine ⟨fun n x => congrArg (a • ·) (hz.1 n x), hz.2.1.const_smul a, ?_⟩
  simp only [Pi.smul_apply, integral_smul, hz.2.2]

theorem strain_const (c : Cell d) (F : V d) : strain c F (fun _ => F) :=
  ⟨atMean_const c F, 0, 0, weakGradient_zero c, by simp [sym_zero]⟩

theorem strain_add (hz : strain c F z) (hy : strain c H y) : strain c (F+H) (z+y) := by
  obtain ⟨hz,w,G,hG,hx⟩ := hz
  obtain ⟨hy,v,K,hK,ht⟩ := hy
  refine ⟨atMean_add hz hy, w+v, G+K, weakGradient_add hG hK, ?_⟩
  filter_upwards [hx, ht] with x hx ht
  simp only [Pi.add_apply, hx, ht, sym_add]
  ac_rfl

theorem strain_smul (hz : strain c F z) (a : ℝ) : strain c (a • F) (a • z) := by
  obtain ⟨hz,w,G,hG,hx⟩ := hz
  refine ⟨atMean_smul hz a, a • w, a • G, weakGradient_smul hG a, ?_⟩
  filter_upwards [hx] with x hx
  simp only [Pi.smul_apply, hx, smul_add, sym_smul]

theorem stress_const (c : Cell d) (F : V d) : stress c F (fun _ => F) := by
  refine ⟨atMean_const c F, ?_⟩
  intro w G h
  have hi := h.2.2.2.1.integrable (by norm_num)
  change (∫ x, ⟪(symMap d) (G x), F⟫_ℝ ∂c.avg) = 0
  simp_rw [show ∀ x, ⟪symMap d (G x), F⟫_ℝ = ⟪F, symMap d (G x)⟫_ℝ from
    fun _ => real_inner_comm _ _]
  erw [integral_inner (𝕜 := ℝ) ((memLp_sym h.2.2.2.1).integrable (by norm_num)) F]
  change ⟪F, ∫ x, (symMap d) (G x) ∂c.avg⟫_ℝ = 0
  rw [(symMap d).integral_comp_comm hi, weakGradient_mean h, map_zero, inner_zero_right]

theorem stress_add (hz : stress c F z) (hy : stress c H y) : stress c (F+H) (z+y) := by
  refine ⟨atMean_add hz.1 hy.1, ?_⟩
  intro w G h
  have hm := memLp_sym h.2.2.2.1
  simp only [Pi.add_apply, inner_add_right]
  rw [integral_add (integrable_inner hm hz.1.2.1) (integrable_inner hm hy.1.2.1),
    hz.2 w G h, hy.2 w G h, add_zero]

theorem stress_smul (hz : stress c F z) (a : ℝ) : stress c (a • F) (a • z) := by
  refine ⟨atMean_smul hz.1 a, ?_⟩
  intro w G h
  have he (x) : ⟪sym (G x), (a • z) x⟫_ℝ = a * ⟪sym (G x), z x⟫_ℝ :=
    real_inner_smul_right (sym (G x)) (z x) a
  simp only [he, integral_const_mul, hz.2 w G h, mul_zero]

theorem primal_atMean (hz : primal c p F z) : atMean c F z := by
  cases p <;> exact hz.1

theorem primal_const (c : Cell d) (p : Phase) (F : V d) :
    primal c p F (fun _ => F) := by
  cases p
  · exact strain_const c F
  · exact stress_const c F

theorem primal_add (hz : primal c p F z) (hy : primal c p H y) :
    primal c p (F+H) (z+y) := by
  cases p
  · exact strain_add hz hy
  · exact stress_add hz hy

theorem primal_smul (hz : primal c p F z) (a : ℝ) : primal c p (a • F) (a • z) := by
  cases p
  · exact strain_smul hz a
  · exact stress_smul hz a

theorem primal_sub (hz : primal c p F z) (hy : primal c p H y) :
    primal c p (F-H) (z-y) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using primal_add hz (primal_smul hy (-1))

/-- Work splits into the work at the means and a fluctuation integral,
which vanishes by equilibrium tested against the compatible displacement. -/
theorem strain_stress_work (hz : strain c F z) (hy : stress c H y) :
    (∫ x, ⟪z x, y x⟫_ℝ ∂c.avg) = ⟪F,H⟫_ℝ := by
  obtain ⟨_,w,G,hG,hx⟩ := hz
  have hm := hy.1.2.1
  calc
    _ = ∫ x, ⟪F, y x⟫_ℝ + ⟪sym (G x), y x⟫_ℝ ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [hx] with x hx
      rw [hx, inner_add_left]
    _ = _ := by
      rw [integral_add (integrable_inner (memLp_const F) hm)
          (integrable_inner (memLp_sym hG.2.2.2.1) hm),
        integral_inner (hm.integrable (by norm_num)), hy.1.2.2, hy.2 w G hG, add_zero]

theorem work (hz : primal c p F z) (hy : primal c p.other H y) :
    (∫ x, ⟪z x,y x⟫_ℝ ∂c.avg) = ⟪F,H⟫_ℝ := by
  cases p
  · exact strain_stress_work hz hy
  · simp_rw [show ∀ x, ⟪z x, y x⟫_ℝ = ⟪y x, z x⟫_ℝ from fun _ => real_inner_comm _ _, real_inner_comm H F]
    exact strain_stress_work hy hz

end Milton.P8
