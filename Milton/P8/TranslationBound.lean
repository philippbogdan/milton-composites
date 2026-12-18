import Milton.P8.Korn

/-!
Differences of a weak displacement are controlled by its directional
derivative, with no pointwise representatives assumed. Parseval reduces
the estimate to the chord length bound on the unit circle.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {c : Cell d} {w : X d → X d} {G : X d → Array₂ d}
variable {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ}

section
attribute [local instance] instMeasureSpaceUnitAddCircle

local instance torusHaar : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

theorem shifted_mem {E : Type*} [NormedAddCommGroup E] {f : X d → E}
    (hp : periodic L f) (h : MemLp f 2 (periodMeasure L)) (q : X d) :
    MemLp (fun x => f (x+q)) 2 (periodMeasure L) := by
  have e := representative_measurableEmbedding L
  rw [← (representative_measurePreserving L).map_eq,e.memLp_map_measure_iff] at h ⊢
  have he (t : UnitAddTorus (Fin d)) :
      f (representative L t + q) = f (representative L (t + reducePeriod L q)) :=
    hp.eq_of_reducePeriod_eq (by simp only [reducePeriod_add, reducePeriod_representative])
  simpa only [Function.comp_def,he] using!
    h.comp_measurePreserving (measurePreserving_add_right volume (reducePeriod L q))

end

theorem shift_read {f g : X d → ℝ} (hp : periodic c.lattice f) (hf : MemLp f 2 c.avg)
    (hg : periodic c.lattice g) (hm : MemLp g 2 c.avg) (q : X d) (α β : ℝ)
    (he : ∀ x, g (x-q) = α * cw c.lattice k x + β * sw c.lattice k x) :
    (∫ x, (f (x+q)-f x) * g x ∂c.avg) =
      α * (∫ x, f x * cw c.lattice k x ∂c.avg) +
      β * (∫ x, f x * sw c.lattice k x ∂c.avg) - ∫ x, f x * g x ∂c.avg := by
  have hp' : periodic c.lattice (fun x => f x * g (x-q)) := by
    intro n x
    dsimp
    rw [hp n x,add_sub_right_comm,hg n (x-q)]
  have htr : (∫ x, f (x+q) * g x ∂c.avg) = ∫ x, f x * g (x-q) ∂c.avg := by
    simpa only [add_sub_cancel_right,Cell.avg] using integral_add_periodic_univ hp' q
  have h₁ : Integrable (fun x => f x * cw c.lattice k x) c.avg :=
    hf.integrable_mul (memLp_continuous c (cw_smooth _ _).continuous)
  have h₂ : Integrable (fun x => f x * sw c.lattice k x) c.avg :=
    hf.integrable_mul (memLp_continuous c (sw_smooth _ _).continuous)
  simp_rw [sub_mul]
  have h₃ : Integrable (fun x => f (x+q) * g x) c.avg := (shifted_mem hp hf q).integrable_mul hm
  have h₄ : Integrable (fun x => f x * g x) c.avg := hf.integrable_mul hm
  rw [integral_sub h₃ h₄,htr]
  congr 1
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul α) (h₂.const_mul β)]
  apply integral_congr_ae
  filter_upwards with x
  rw [he]
  ring

theorem chord_bound (θ C S : ℝ) :
    (Real.cos θ * C + Real.sin θ * S - C)^2 +
      (-Real.sin θ * C + Real.cos θ * S - S)^2 ≤ (θ*S)^2 + (-θ*C)^2 := by
  have hc : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
    have h : Real.sin (θ/2) ^ 2 ≤ (θ/2) ^ 2 := by
      have hs := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (Real.hasDerivAt_sin x).differentiableAt)
        (C := 1) (fun x _ => by rw [(Real.hasDerivAt_sin x).deriv,Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        (Set.mem_univ 0) (Set.mem_univ (θ/2))
      have h' : |Real.sin (θ/2)| ≤ |θ/2| := by simpa only [Real.sin_zero,sub_zero,one_mul,Real.norm_eq_abs] using hs
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2
    have h₂ := Real.cos_two_mul' (θ/2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at h₂
    nlinarith only [h,h₂,Real.sin_sq_add_cos_sq (θ/2)]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1 - 2*Real.cos θ) * (C^2+S^2) := by ring
    _ ≤ _ := by
      rw [Real.sin_sq_add_cos_sq]
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ C^2+S^2 by positivity)]

theorem single_decomposition (q : X d) :
    (∑ j, q j • (Pi.single j 1 : X d)) = q := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

def row (q : X d) (i : Fin d) : Array₂ d →L[ℝ] ℝ :=
  ∑ j, q j • ((ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Array₂ d →L[ℝ] X d))

theorem row_apply (q : X d) (i : Fin d) (G : Array₂ d) :
    row q i G = ∑ j, q j * G i j := by
  simp only [row,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

theorem row_jac (q : X d) (i : Fin d) (w : X d → X d) (x : X d) :
    row q i (jac w x) = fderiv ℝ w x q i := by
  rw [row_apply]
  conv_rhs => rw [← single_decomposition q,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,jac]

theorem phase_sum (L : Lattice d) (k : Fin d → ℤ) (q : X d) :
    (∑ j, q j * (2 * Real.pi * waveVector L k j)) = wave L k q := by
  calc
    _ = ∑ j, phaseMap L k (q j • Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      rfl
    _ = _ := by rw [← map_sum,single_decomposition]; rfl

theorem row_read (h : WavePair c.lattice k u v a)
    (hg : weakGradient c w G) (i : Fin d) (q : X d) :
    (∫ x, row q i (G x) * u x ∂c.avg) =
      ∑ j, q j * ((-a * (∫ x, w x i * v x ∂c.avg)) * waveVector c.lattice k j) := by
  have hi (j : Fin d) : Integrable (fun x => q j * (G x i j * u x)) c.avg :=
    ((memLp_entry hg.2.2.2.1 i j).integrable_mul (memLp_continuous c h.smooth.continuous)).const_mul _
  simp_rw [row_apply,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const_mul,h.weak_gradient_mode hg, mul_assoc]

theorem shift_fourier (hw : weakGradient c w G) (q : X d) (i : Fin d) (k : Fin d → ℤ) :
    (∫ x, (w (x+q) i - w x i) * cw c.lattice k x ∂c.avg)^2 +
      (∫ x, (w (x+q) i - w x i) * sw c.lattice k x ∂c.avg)^2 ≤
    (∫ x, row q i (G x) * cw c.lattice k x ∂c.avg)^2 +
      (∫ x, row q i (G x) * sw c.lattice k x ∂c.avg)^2 := by
  let θ := wave c.lattice k q
  have hp : periodic c.lattice (fun x => w x i) := fun n x => congrFun (hw.1 n x) i
  have hf := memLp_coord hw.2.2.1 i
  have he (x : X d) : wave c.lattice k (x-q) = wave c.lattice k x - θ :=
    map_sub (phaseMap c.lattice k) x q
  rw [shift_read (k := k) hp hf (cw_periodic _ _) (memLp_continuous _ (cw_smooth _ _).continuous)
        q (Real.cos θ) (Real.sin θ) (by
          intro x
          rw [cw,he,Real.cos_sub,cw,sw]
          ring),
      shift_read (k := k) hp hf (sw_periodic _ _) (memLp_continuous _ (sw_smooth _ _).continuous)
        q (-Real.sin θ) (Real.cos θ) (by
          intro x
          rw [sw,he,Real.sin_sub,cw,sw]
          ring),
      row_read (cw_pair _ _) hw,row_read (sw_pair _ _) hw]
  refine (chord_bound θ _ _).trans ?_
  apply le_of_eq
  congr 2
  · unfold θ
    rw [← phase_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold θ
    rw [← phase_sum,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The translation estimate in one component and an arbitrary direction. -/
theorem translation_bound (hw : weakGradient c w G) (q : X d) (i : Fin d) :
    (∫ x, (w (x+q) i - w x i)^2 ∂c.avg) ≤ ∫ x, (row q i (G x))^2 ∂c.avg := by
  have hm := memLp_coord hw.2.2.1 i
  have ht := shifted_mem (L := c.lattice) (fun n x => congrFun (hw.1 n x) i) hm q
  exact hasSum_le (shift_fourier hw q i) (periodicParseval c.lattice (ht.sub hm))
    (periodicParseval c.lattice (memLp_clm hw.2.2.2.1 (row q i)))

theorem translation_bound_smul (hw : weakGradient c w G) (t : ℝ) (q : X d) (i : Fin d) :
    (∫ x, (w (x+t • q) i - w x i)^2 ∂c.avg) ≤
      t^2 * ∫ x, (row q i (G x))^2 ∂c.avg := by
  refine (translation_bound hw (t • q) i).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [row_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_pow]

end Milton.P8.Rigid
