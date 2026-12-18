import Milton.Defs.P6Cell
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
The orthogonal projection onto electric fields supported in one phase is
componentwise multiplication by the phase indicator. No boundary condition
or regularity of the phase is assumed.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory
open scoped Topology InnerProductSpace Classical

variable (s : Set T)

private def cut [hs : Fact (MeasurableSet s)] (u : H) : H :=
  ((Lp.memLp u).indicator hs.out.nullMeasurableSet).toLp _

private theorem cut_apply [hs : Fact (MeasurableSet s)] (u : H) :
    ∀ᵐ x : T, cut s u x = if x ∈ s then u x else 0 := by
  exact ((Lp.memLp u).indicator hs.out.nullMeasurableSet).coeFn_toLp

/-- Scalar restriction to a measurable phase, with zero extension. -/
def restrictOp [Fact (MeasurableSet s)] : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := cut s
       map_add' := by
         intro u v
         apply Lp.ext
         filter_upwards [cut_apply s (u + v), Lp.coeFn_add u v, cut_apply s u, cut_apply s v,
           Lp.coeFn_add (cut s u) (cut s v)] with x h₁ h₂ h₃ h₄ h₅
         rw [h₁, h₂, h₅, Pi.add_apply, Pi.add_apply, h₃, h₄]
         split <;> simp
       map_smul' := by
         intro c u
         simp only [RingHom.id_apply]
         apply Lp.ext
         filter_upwards [cut_apply s (c • u), Lp.coeFn_smul c u, cut_apply s u,
           Lp.coeFn_smul c (cut s u)] with x h₁ h₂ h₃ h₄
         by_cases hx : x ∈ s <;> simp [h₁, h₂, h₃, h₄, hx] } : H →ₗ[ℂ] H) 1 (by
      intro u
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      change ∀ᵐ x : T, ‖cut s u x‖ ≤ ‖u x‖
      filter_upwards [cut_apply s u] with x hx
      by_cases h : x ∈ s <;> simp [hx, h])

theorem restrictOp_apply [Fact (MeasurableSet s)] (u : H) :
    ∀ᵐ x : T, restrictOp s u x = if x ∈ s then u x else 0 :=
  cut_apply s u

/-- The closed subspace of fields vanishing off s almost everywhere. -/
def phase : Submodule ℂ W where
  carrier := {v | ∀ i : Fin 3, ∀ᵐ x : T, x ∉ s → v i x = 0}
  zero_mem' := by
    intro i
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure T)] with x hx
    exact fun _ => hx
  add_mem' := by
    intro v w hv hw i
    change ∀ᵐ x : T, x ∉ s → (v i + w i) x = 0
    filter_upwards [hv i, hw i, Lp.coeFn_add (v i) (w i)] with x hvx hwx hx
    intro h
    rw [hx, Pi.add_apply, hvx h, hwx h, add_zero]
  smul_mem' := by
    intro c v hv i
    change ∀ᵐ x : T, x ∉ s → (c • v i) x = 0
    filter_upwards [hv i, Lp.coeFn_smul c (v i)] with x hvx hx
    intro h
    simp [hx, hvx h]

variable [Fact (MeasurableSet s)]

private def clipped (v : W) : W := WithLp.toLp 2 fun i => restrictOp s (v i)

private theorem clipped_mem (v : W) : clipped s v ∈ phase s := by
  intro i
  change ∀ᵐ x : T, x ∉ s → restrictOp s (v i) x = 0
  filter_upwards [restrictOp_apply s (v i)] with x hx
  exact fun h => hx.trans (by simp [h])

private theorem clipped_normal (v w : W) (hw : w ∈ phase s) :
    ⟪v - clipped s v, w⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change ⟪v i - restrictOp s (v i), w i⟫_ℂ = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_sub (v i) (restrictOp s (v i)), restrictOp_apply s (v i), hw i]
    with x he hc hwx
  by_cases h : x ∈ s
  · rw [he, Pi.sub_apply, hc]
    simp [h]
  · simp [hwx h]

instance phase_hasOrthogonalProjection : (phase s).HasOrthogonalProjection :=
  ⟨fun v => ⟨clipped s v, clipped_mem s v,
    (Submodule.mem_orthogonal' _ _).2 (clipped_normal s v)⟩⟩

theorem phase_apply (E : W) (i : Fin 3) :
    ∀ᵐ x : T, (phase s).starProjection E i x = if x ∈ s then E i x else 0 := by
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero (clipped_mem s E) (clipped_normal s E)]
  exact restrictOp_apply s (E i)

end Milton.P6
