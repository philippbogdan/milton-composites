import Milton.P8.GradientWave
import Milton.Common.Periodic.Parseval

/-!
Periodic Korn and Poincaré inequalities on arbitrary physical lattices.
The estimates apply directly to the weak period equations. No smoothness
or extension hypothesis on the elastic set is needed.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff

variable {d : ℕ} {c : Cell d} {w : X d → X d} {G : X d → Array₂ d}
variable {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ}

theorem rank_one_korn (b n : X d) :
    (∑ i, ∑ j, (b i * n j)^2) ≤
      2 * ∑ i, ∑ j, ((b i * n j + b j * n i)/2)^2 := by
  have h1 :
      (2 : ℝ) * (∑ i, ∑ j, ((b i * n j + b j * n i)/2)^2) =
        (∑ i, ∑ j, (((b i * n j)^2 + (b j * n i)^2)/2 + b i*n i*(b j*n j))) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hswap : (∑ i, ∑ j, (b j * n i)^2) = ∑ i, ∑ j, (b i * n j)^2 :=
    Finset.sum_comm
  rw [h1]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_mul, hswap]
  linarith [sq_nonneg (∑ i, b i * n i)]

def fullRead (c : Cell d) (u : X d → ℝ) (G : X d → Array₂ d) : ℝ :=
  ∑ i, ∑ j, (∫ x, G x i j * u x ∂c.avg)^2

def symEntries (G : X d → Array₂ d) : X d → Array₂ d :=
  fun x i j => (G x i j + G x j i) / 2

theorem symEntries_mem (hg : MemLp G 2 c.avg) (i j : Fin d) :
    MemLp (fun x => symEntries G x i j) 2 c.avg :=
  memLp_clm (memLp_sym hg) (coeff i j)

theorem symEntries_integral (hg : MemLp G 2 c.avg) (hu : MemLp u 2 c.avg)
    (i j : Fin d) :
    (∫ x, symEntries G x i j * u x ∂c.avg) =
      ((∫ x, G x i j * u x ∂c.avg) + (∫ x, G x j i * u x ∂c.avg)) / 2 := by
  have hi : Integrable (fun x => G x i j * u x) c.avg :=
    (memLp_entry hg i j).integrable_mul hu
  have hj : Integrable (fun x => G x j i * u x) c.avg :=
    (memLp_entry hg j i).integrable_mul hu
  simp only [symEntries, div_mul_eq_mul_div, add_mul, integral_div, integral_add hi hj]

theorem WavePair.korn_mode (h : WavePair c.lattice k u v a) (hw : weakGradient c w G) :
    fullRead c u G ≤ 2 * fullRead c u (symEntries G) := by
  have hu := memLp_continuous c h.smooth.continuous
  simp only [fullRead, symEntries_integral hw.2.2.2.1 hu, h.weak_gradient_mode hw]
  exact rank_one_korn (fun i => -a * ∫ x, w x i * v x ∂c.avg) (waveVector c.lattice k)

def vectorRead (c : Cell d) (u : X d → ℝ) (w : X d → X d) : ℝ :=
  ∑ i, (∫ x, w x i * u x ∂c.avg)^2

theorem WavePair.poincare_mode (h : WavePair c.lattice k u v a) (hw : weakGradient c w G) :
    fullRead c u G = a^2 * (∑ j, (waveVector c.lattice k j)^2) * vectorRead c v w := by
  simp only [fullRead, vectorRead, h.weak_gradient_mode hw, mul_pow, neg_sq,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

def fullSquared (c : Cell d) (G : X d → Array₂ d) : ℝ :=
  ∑ i, ∑ j, ∫ x, (G x i j) ^ 2 ∂c.avg

def vectorSquared (c : Cell d) (w : X d → X d) : ℝ :=
  ∑ i, ∫ x, (w x i) ^ 2 ∂c.avg

theorem full_parseval (hg : ∀ i j, MemLp (fun x => G x i j) 2 c.avg) :
    HasSum (fun k => fullRead c (cw c.lattice k) G + fullRead c (sw c.lattice k) G)
      (fullSquared c G) := by
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => periodicParseval c.lattice (hg i j)
  simpa only [fullRead, fullSquared, cw, sw, Finset.sum_add_distrib, Cell.avg] using hs

theorem vector_parseval (hw : MemLp w 2 c.avg) :
    HasSum (fun k => vectorRead c (cw c.lattice k) w + vectorRead c (sw c.lattice k) w)
      (vectorSquared c w) := by
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    periodicParseval c.lattice (memLp_coord hw i)
  simpa only [vectorRead, vectorSquared, cw, sw, Finset.sum_add_distrib, Cell.avg] using hs

theorem full_korn (hw : weakGradient c w G) :
    fullSquared c G ≤ 2 * fullSquared c (symEntries G) := by
  have hg := hw.2.2.2.1
  refine hasSum_le ?_ (full_parseval (memLp_entry hg))
    ((full_parseval (symEntries_mem hg)).mul_left 2)
  intro k
  rw [mul_add]
  exact add_le_add ((cw_pair _ k).korn_mode hw) ((sw_pair _ k).korn_mode hw)

theorem zero_coord_mean (hw : MemLp w 2 c.avg) (hm : (∫ x, w x ∂c.avg) = 0) (i : Fin d) :
    (∫ x, w x i ∂c.avg) = 0 := by
  let L : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (∫ x, L (w x) ∂c.avg) = 0
  rw [L.integral_comp_comm (hw.integrable (by norm_num)), hm, map_zero]

theorem full_poincare (c : Cell d) :
    ∃ s : ℝ, 0 < s ∧ ∀ (w : X d → X d) (G : X d → Array₂ d), weakGradient c w G →
      (∫ x, w x ∂c.avg) = 0 → s * vectorSquared c w ≤ fullSquared c G := by
  obtain ⟨r,hr,h⟩ := waveVector_lower c.lattice
  let a := 2 * Real.pi
  have ha : 0 < a := mul_pos zero_lt_two Real.pi_pos
  refine ⟨a^2 * r, mul_pos (sq_pos_of_pos ha) hr, ?_⟩
  intro w G hw hm
  have hg := hw.2.2.2.1
  refine hasSum_le ?_ ((vector_parseval hw.2.2.1).mul_left _) (full_parseval (memLp_entry hg))
  intro k
  by_cases hk : k = 0
  · have h1 : 0 ≤ fullRead c (cw c.lattice k) G + fullRead c (sw c.lattice k) G :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply le_trans _ h1
    simp [hk, vectorRead, cw, sw, wave, zero_coord_mean hw.2.2.1 hm]
  · rw [(cw_pair c.lattice k).poincare_mode hw, (sw_pair c.lattice k).poincare_mode hw,
      neg_sq, add_comm (_ * vectorRead c (sw c.lattice k) w), ← mul_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h _ hk) (sq_nonneg a))
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The norm in the weak gradient model is the supremum over coordinates. -/
theorem norm_sq_le_sum {E : Type} [NormedAddCommGroup E] (x : Fin d → E) :
    ‖x‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  have hp : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  exact (Real.le_sqrt (norm_nonneg _) hp).mpr
    (Finset.single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem vector_integral_le (hw : MemLp w 2 c.avg) :
    (∫ x, ‖w x‖ ^ 2 ∂c.avg) ≤ vectorSquared c w := by
  have h (i : Fin d) : Integrable (fun x => (w x i)^2) c.avg :=
    (memLp_coord hw i).integrable_sq
  unfold vectorSquared
  rw [← integral_finsetSum _ (fun i _ => h i)]
  apply integral_mono hw.norm.integrable_sq (integrable_finsetSum _ (fun i _ => h i))
  intro x
  simpa only [Real.norm_eq_abs, sq_abs] using norm_sq_le_sum (w x)

theorem full_integral_le (hg : MemLp G 2 c.avg) :
    (∫ x, ‖G x‖ ^ 2 ∂c.avg) ≤ fullSquared c G := by
  have h (i : Fin d) : MemLp (fun x => G x i) 2 c.avg :=
    memLp_clm hg (ContinuousLinearMap.proj i)
  have hi (i : Fin d) : Integrable (fun x => ‖G x i‖^2) c.avg := (h i).norm.integrable_sq
  calc
    _ ≤ ∫ x, ∑ i, ‖G x i‖^2 ∂c.avg := by
      apply integral_mono hg.norm.integrable_sq (integrable_finsetSum _ (fun i _ => hi i))
      exact fun x => norm_sq_le_sum (G x)
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_le_sum (fun i _ => vector_integral_le (h i))

theorem full_sym_eq (hg : MemLp G 2 c.avg) :
    fullSquared c (symEntries G) = ∫ x, ‖sym (G x)‖^2 ∂c.avg := by
  have hi (i j : Fin d) : Integrable (fun x => (symEntries G x i j)^2) c.avg :=
    (symEntries_mem hg i j).integrable_sq
  calc
    _ = ∫ x, ∑ i, ∑ j, (symEntries G x i j)^2 ∂c.avg := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hi i j)).symm)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change _ = ‖(sym (G x)).val‖^2
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl

theorem periodic_korn (hw : weakGradient c w G) :
    (∫ x, ‖G x‖^2 ∂c.avg) ≤ 2 * ∫ x, ‖sym (G x)‖^2 ∂c.avg := by
  have h := full_korn hw
  rw [full_sym_eq hw.2.2.2.1] at h
  exact (full_integral_le hw.2.2.2.1).trans h

theorem periodic_korn_poincare (c : Cell d) :
    ∃ s : ℝ, 0 < s ∧ ∀ (w : X d → X d) (G : X d → Array₂ d), weakGradient c w G →
      (∫ x, w x ∂c.avg) = 0 →
      s * (∫ x, ‖w x‖^2 ∂c.avg) ≤ 2 * ∫ x, ‖sym (G x)‖^2 ∂c.avg := by
  obtain ⟨s,hs,h⟩ := full_poincare c
  refine ⟨s,hs,?_⟩
  intro w G hw hm
  have hk := full_korn hw
  rw [full_sym_eq hw.2.2.2.1] at hk
  exact (mul_le_mul_of_nonneg_left (vector_integral_le hw.2.2.1) hs.le).trans
    ((h w G hw hm).trans hk)

end Milton.P8
