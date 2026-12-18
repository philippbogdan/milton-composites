import Milton.Common.Periodic.Field
import Milton.Common.Periodic.Symbol

/-! The two closed spaces of mean-zero fluctuations inside whole-cell L².
Membership of a finite Fourier field always means equality almost everywhere. -/

noncomputable section
namespace Milton.Bounds

open MeasureTheory Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign} {F : V d} {z : Wave d}

scoped instance l2fieldNormed (d : ℕ) : NormedAddCommGroup (L2Field d) := by infer_instance
scoped instance l2fieldInner (d : ℕ) : InnerProductSpace ℝ (L2Field d) := by infer_instance
scoped instance l2fieldComplete (d : ℕ) : CompleteSpace (L2Field d) := by infer_instance

def finiteModes (K : Lattice d) (σ : Sign) : Submodule ℝ (L2Field d) where
  carrier := {x | ∃ v ∈ modes K σ, ⇑x =ᵐ[volume] v}
  zero_mem' := ⟨0, (modes K σ).zero_mem, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro x y ⟨v,hv,hx⟩ ⟨w,hw,hy⟩
    exact ⟨v+w, (modes K σ).add_mem hv hw, (Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro c x ⟨v,hv,hx⟩
    refine ⟨c • v, (modes K σ).smul_mem c hv, (Lp.coeFn_smul c x).trans ?_⟩
    filter_upwards [hx] with t ht
    simp only [Pi.smul_apply, ht]

def fluctuations (K : Lattice d) (σ : Sign) : Submodule ℝ (L2Field d) :=
  (finiteModes K σ).topologicalClosure

theorem fluctuations_closed (K : Lattice d) (σ : Sign) :
    IsClosed (fluctuations K σ : Set (L2Field d)) :=
  (finiteModes K σ).isClosed_topologicalClosure

theorem trial.mem_finiteModes (hz : trial K σ F z) :
    hz.memLp.toLp z - constantField d F ∈ finiteModes K σ := by
  refine ⟨z - fun _ => F, hz, (Lp.coeFn_sub ..).trans ?_⟩
  exact hz.memLp.coeFn_toLp.sub (constantField_ae F)

theorem trial.mem_fluctuations (hz : trial K σ F z) :
    hz.memLp.toLp z - constantField d F ∈ fluctuations K σ :=
  (finiteModes K σ).le_topologicalClosure hz.mem_finiteModes

theorem finiteModes_trial {x : L2Field d} (hx : x ∈ finiteModes K σ) (F : V d) :
    ∃ z : Wave d, ∃ h : trial K σ F z, h.memLp.toLp z = x + constantField d F := by
  obtain ⟨v,hv,hx⟩ := hx
  let z : Wave d := v + fun _ => F
  have h : trial K σ F z := by
    rw [trial_iff]
    unfold z
    rwa [add_sub_cancel_right]
  refine ⟨z, h, Lp.ext ?_⟩
  exact h.memLp.coeFn_toLp.trans ((hx.add (constantField_ae F)).symm.trans (Lp.coeFn_add ..).symm)

theorem fluctuations_orthogonal_iff {x : L2Field d} :
    x ∈ (fluctuations K σ)ᗮ ↔ ∀ y ∈ finiteModes K σ, ⟪y,x⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h y hy => h y ((finiteModes K σ).le_topologicalClosure hy), ?_⟩
  intro h
  exact closure_minimal (t := {y | ⟪y,x⟫_ℝ = 0}) (fun y hy => h y hy)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

theorem finiteModes_orthogonal {x : L2Field d} (hx : x ∈ finiteModes K σ) :
    x ∈ (fluctuations K σ.flip)ᗮ := by
  obtain ⟨v,hv,hx⟩ := hx
  apply fluctuations_orthogonal_iff.mpr
  rintro y ⟨w,hw,hy⟩
  rw [real_inner_comm, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (modes_inner_zero hv hw)
  filter_upwards [hx,hy] with t ht hu
  rw [ht,hu]

theorem opposite_orthogonal (K : Lattice d) (σ : Sign) :
    fluctuations K σ ≤ (fluctuations K σ.flip)ᗮ :=
  (finiteModes K σ).topologicalClosure_minimal (fun _ hx => finiteModes_orthogonal hx)
    (Submodule.isClosed_orthogonal _)

theorem constant_orthogonal (K : Lattice d) (σ : Sign) (F : V d) :
    constantField d F ∈ (fluctuations K σ)ᗮ := by
  apply fluctuations_orthogonal_iff.mpr
  rintro x ⟨v,hv,hx⟩
  rw [real_inner_comm, L2.inner_def]
  calc
    _ = ∫ t, ⟪F,v t⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [constantField_ae F,hx] with t ht hu
      rw [ht,hu]
    _ = 0 := by rw [integral_inner (modes_integrable hv), modes_integral hv, inner_zero_right]

theorem fluctuations_mean_zero {x : L2Field d} (hx : x ∈ fluctuations K σ) :
    meanField d x = 0 := by
  apply ext_inner_left ℝ
  intro F
  rw [meanField_inner, inner_zero_right]
  exact (Submodule.mem_orthogonal' _ _).mp (constant_orthogonal K σ F) _ hx

end Milton.Bounds
