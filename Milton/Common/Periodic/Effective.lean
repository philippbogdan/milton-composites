import Milton.Common.Periodic.Corrector
import Milton.Common.Periodic.Good
import Milton.Common.Periodic.Complete

/-! Every uniformly elliptic layout has a response in both signed
principles, with mutually inverse effective operators. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {W : Density d} {h : ℝ}

structure CellSolutions (L : Law W h) (K : Lattice d) where
  field : Sign → V d →L[ℝ] L2Field d
  variation : ∀ σ F, field σ F - constantField d F ∈ fluctuations K σ
  stationary : ∀ σ F, L.op σ (field σ F) ∈ (fluctuations K σ)ᗮ

namespace Law

theorem pos (L : Law W h) (hh : 0 < h) (σ : Sign) (x : L2Field d) (hx : x ≠ 0) :
    0 < ⟪x, L.op σ x⟫_ℝ :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr hh) (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (L.coercive σ x)

theorem nonneg (L : Law W h) (hh : 0 < h) (σ : Sign) (x : L2Field d) :
    0 ≤ ⟪x, L.op σ x⟫_ℝ :=
  le_trans (mul_nonneg (inv_pos.mpr hh).le (sq_nonneg _)) (L.coercive σ x)

theorem cellSolutions (L : Law W h) (hh : 0 < h) (K : Lattice d) :
    Nonempty (CellSolutions L K) := by
  choose R hr using fun σ => Milton.Periodic.corrector_exists (H := L2Field d)
    (fluctuations K σ) (fluctuations_closed K σ) (L.op σ) (inv_pos.mpr hh) (L.coercive σ)
  exact ⟨⟨fun σ => (R σ).comp (constantField d),
    fun σ F => (hr σ (constantField d F)).1, fun σ F => (hr σ (constantField d F)).2⟩⟩

end Law

namespace CellSolutions

variable {L : Law W h} (S : CellSolutions L K)

def tensor (σ : Sign) : Tensor d :=
  (meanField d).comp ((L.op σ).comp (S.field σ))

theorem tensor_apply (σ : Sign) (F : V d) :
    S.tensor σ F = meanField d (L.op σ (S.field σ F)) := rfl

theorem mean (σ : Sign) (F : V d) : meanField d (S.field σ F) = F := by
  have he := fluctuations_mean_zero (S.variation σ F)
  rw [meanField_sub, meanField_constantField, sub_eq_zero] at he
  exact he

theorem field_orthogonal (σ : Sign) (F : V d) :
    S.field σ F ∈ (fluctuations K σ.flip)ᗮ := by
  apply ((fluctuations K σ.flip)ᗮ.sub_mem_iff_left (constant_orthogonal K σ.flip F)).mp
  exact opposite_orthogonal K σ (S.variation σ F)

theorem response_inner (σ : Sign) (F G : V d) :
    ⟪F, S.tensor σ G⟫_ℝ = ⟪S.field σ F, L.op σ (S.field σ G)⟫_ℝ := by
  rw [S.tensor_apply, meanField_inner]
  have he := (Submodule.mem_orthogonal _ _).mp (S.stationary σ G) _ (S.variation σ F)
  rw [inner_sub_left, sub_eq_zero] at he
  exact he.symm

theorem tensor_pd (hh : 0 < h) (σ : Sign) : pd (S.tensor σ) := by
  constructor
  · intro F G
    rw [real_inner_comm G, S.response_inner, S.response_inner, L.symm, real_inner_comm]
  · intro F hF
    rw [quad, S.response_inner]
    apply L.pos hh
    intro hf
    have hm := S.mean σ F
    rw [hf] at hm
    exact hF (hm.symm.trans (by rw [meanField_integral]; simp))

theorem tensor_inverse (hh : 0 < h) (σ : Sign) (F : V d) :
    S.tensor σ.flip (S.tensor σ F) = F := by
  let Y := L.op σ (S.field σ F)
  let Z := S.field σ.flip (S.tensor σ F)
  have hy : Y - constantField d (S.tensor σ F) ∈ fluctuations K σ.flip :=
    orthogonal_split (S.stationary σ F)
  have hz : Z - constantField d (S.tensor σ F) ∈ fluctuations K σ.flip :=
    S.variation _ _
  have he : L.op σ.flip Y = S.field σ F := L.inverse _ _
  have heq : Z = Y := by
    apply Milton.Periodic.corrector_unique (G := fluctuations K σ.flip)
      (A := L.op σ.flip) (L.pos hh _) (S.stationary _ _)
    · rw [he]
      exact S.field_orthogonal σ F
    · simpa only [sub_sub_sub_cancel_right] using (fluctuations K σ.flip).sub_mem hz hy
  change meanField d (L.op σ.flip Z) = F
  rw [heq, he, S.mean]

theorem tensor_glb (hh : 0 < h) (σ : Sign) (F : V d) :
    IsGLB {r : ℝ | ∃ z, trial K σ F z ∧ Integrable (fun x => W σ x (z x)) volume ∧
      r = ∫ x, W σ x (z x)} (quad (S.tensor σ) F) := by
  rw [quad, S.response_inner]
  constructor
  · rintro _ ⟨z,hz,_,rfl⟩
    rw [← L.integral σ hz.memLp]
    apply Milton.Periodic.corrector_le (G := fluctuations K σ)
      (A := L.op σ) (L.symm σ) (L.nonneg hh σ) (S.stationary σ F)
    simpa only [sub_sub_sub_cancel_right] using
      (fluctuations K σ).sub_mem hz.mem_fluctuations (S.variation σ F)
  · intro r hr
    let E : L2Field d → ℝ :=
      fun v => ⟪v + constantField d F, L.op σ (v + constantField d F)⟫_ℝ
    have hc : Continuous E := by
      have ha : Continuous (fun v => v + constantField d F) := continuous_id.add continuous_const
      exact ha.inner ((L.op σ).continuous.comp ha)
    have hb : (finiteModes K σ : Set (L2Field d)) ⊆ {v | r ≤ E v} := by
      intro v hv
      obtain ⟨z,hz,he⟩ := finiteModes_trial hv F
      change r ≤ ⟪v + constantField d F, L.op σ (v + constantField d F)⟫_ℝ
      rw [← he, L.integral]
      exact hr ⟨z,hz,L.integrable σ hz.memLp,rfl⟩
    have he := closure_minimal hb (isClosed_le continuous_const hc) (S.variation σ F)
    change r ≤ E (S.field σ F - constantField d F) at he
    unfold E at he
    rwa [sub_add_cancel] at he

theorem effective_pair (hh : 0 < h) :
    effective K W (S.tensor .plus, S.tensor .minus) := by
  refine ⟨⟨S.tensor_pd hh _, S.tensor_pd hh _, fun F =>
      ⟨S.tensor_inverse hh .plus F, S.tensor_inverse hh .minus F⟩⟩, ?_⟩
  intro σ F
  cases σ
  · exact S.tensor_glb hh .plus F
  · exact S.tensor_glb hh .minus F

end CellSolutions

/-- The two infima use finite trigonometric fields at the same layout.
Existence and the inverse relation are consequences of the cell problem. -/
theorem Good.effective (hw : Good W h) (K : Lattice d) : ∃ p, effective K W p := by
  obtain ⟨L⟩ := hw.law
  obtain ⟨S⟩ := L.cellSolutions hw.pos K
  exact ⟨_, S.effective_pair hw.pos⟩

theorem realizesAll_of_good {A : Family d} (hw : ∀ W, A W → Good W h) : realizesAll A :=
  fun W hW K => (hw W hW).effective K

end Milton.Bounds
