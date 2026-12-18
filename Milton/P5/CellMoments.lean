import Milton.P5.CellModes

/-!
Cell moments are ordinary L² pairings. The mixed moment is computed by
restricting both transformed fields to the same phase. All statements in
this module allow arbitrary measurable subsets of the square torus.
-/

noncomputable section
namespace Milton.P5
open MeasureTheory Milton.Transport
open scoped Milton.Transport InnerProductSpace Classical

variable {S : Set (T 2)} (hs : MeasurableSet S)

def mark : H 2 := indicatorConstLp 2 hs (measure_ne_top _ _) 1

theorem mark_ae : ∀ᵐ x : T 2, mark hs x = if x ∈ S then 1 else 0 :=
  indicatorConstLp_coeFn

theorem mark_integral : (∫ x : T 2, mark hs x) = volume.real S := by
  rw [← integral_indicator_one hs]
  exact integral_congr_ae (mark_ae hs)

theorem mark_sq : ‖mark hs‖^2 = volume.real S := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← mark_integral hs]
  refine integral_congr_ae ?_
  filter_upwards [mark_ae hs] with x hx
  rw [hx,Real.inner_apply]
  split <;> simp

private def restrictPhase (f : H 2) : H 2 :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _

private theorem restrictPhase_ae (f : H 2) :
    ∀ᵐ x : T 2, restrictPhase hs f x = if x ∈ S then f x else 0 :=
  MemLp.coeFn_toLp _

private theorem restrictPhase_contract (f : H 2) : ‖restrictPhase hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrictPhase_ae hs f] with x h
  rw [h]
  split <;> simp

def mask : H 2 →L[ℝ] H 2 :=
  LinearMap.mkContinuous
    ({ toFun := restrictPhase hs
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [restrictPhase_ae hs (f+g), restrictPhase_ae hs f,
           restrictPhase_ae hs g, Lp.coeFn_add f g,
           Lp.coeFn_add (restrictPhase hs f) (restrictPhase hs g)] with x h h₁ h₂ h₃ h₄
         simp only [h₄, Pi.add_apply,h,h₁,h₂,h₃]
         split <;> simp
       map_smul' := by
         intro c f
         apply Lp.ext
         filter_upwards [restrictPhase_ae hs (c • f), restrictPhase_ae hs f,
           Lp.coeFn_smul c f, Lp.coeFn_smul c (restrictPhase hs f)] with x h h₁ h₂ h₃
         simp only [RingHom.id_apply, h₃, Pi.smul_apply, h, h₁, h₂]
         split <;> simp } : H 2 →ₗ[ℝ] H 2)
    1 (fun f => by rw [one_mul]; exact restrictPhase_contract hs f)

theorem mask_ae (f : H 2) :
    ∀ᵐ x : T 2, mask hs f x = if x ∈ S then f x else 0 := restrictPhase_ae hs f

theorem mask_norm (f : H 2) : ‖mask hs f‖ ≤ ‖f‖ := restrictPhase_contract hs f

theorem mark_mask (f : H 2) : ⟪mark hs, mask hs f⟫_ℝ = ⟪mark hs, f⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mark_ae hs,mask_ae hs f] with x h h'
  rw [h,h']
  split <;> simp

def cellData : Moments :=
  (volume.real S,
    fun a => ⟪mark hs, act a (mark hs)⟫_ℝ,
    fun a b => ⟪mask hs (act a (mark hs)), mask hs (act b (mark hs))⟫_ℝ)

theorem cell_regular : Regular (cellData hs) := by
  constructor
  · exact measureReal_nonneg
  · exact measureReal_le_one
  · apply (act_one_le (mark hs)).trans
    rw [mark_sq]
    exact measureReal_le_one
  · intro a b h
    exact act_mono h _
  · intro a b
    simp only [μ,cellData,act_add,inner_add_right]
  · intro c a
    simp only [μ,cellData,act_smul,real_inner_smul_right]
  · intro a b
    exact real_inner_comm _ _
  · intro a b c
    simp only [K,cellData,act_add,map_add,inner_add_left]
  · intro c a b
    simp only [K,cellData,act_smul,map_smul,real_inner_smul_left]
  · intro a
    exact real_inner_self_nonneg
  · intro a
    simp only [K,μ,cellData, ← act_sq,real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (mask_norm hs _)

theorem signal_bound {s : ℝ} {v : V} (ht : 0 < s) (ht' : s < 1/2)
    (hv : v 0 ^2 + v 1 ^2 ≤ 2) : ‖signal s v‖ ≤ 4 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 4)).mpr
  intro n
  rw [signal_apply (by linarith) (by linarith), Real.norm_eq_abs]
  have hpos : 0 < 1+s*q n.val := den_pos (by linarith) (by linarith) n
  rw [m,abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
  exact Trial.m_le ht ht' hv n.val n.property

theorem cell_K_le {s : ℝ} {v : V} (ht : 0 < s) (ht' : s < 1/2)
    (hv : v 0 ^2 + v 1 ^2 ≤ 2) : K (cellData hs) (signal s v) (signal s v) ≤ 16 :=
  ((cell_regular hs).diag_bound _).trans (by
    nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).2
      (signal_bound ht ht' hv)])

end Milton.P5
