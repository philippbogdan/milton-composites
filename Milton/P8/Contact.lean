import Milton.Common.Isotropic
import Milton.Defs.P8

/-!
The rigid phase uses the kinematic restriction on supported dual strains.
All properties refer to the same cell, framework and excluded neighborhood
for every load. The elastic part is the complement of the rigid framework.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ}

/-- Data needed before inserting material into the open exterior of the
framework. The gradient estimate in the full contact lemma is stronger
than the symmetric strain estimate here. -/
structure Contact (R : Submodule ℝ (V d)) (ε : ℝ) (c : Cell d) (U : Set (X d)) : Prop where
  closed : IsClosed c.solidᶜ
  regular : c.avg (frontier c.solid) = 0
  contains : c.solidᶜ ⊆ interior U
  closedU : IsClosed U
  periodicU : periodic c.lattice (fun x => x ∈ U)
  regularU : c.avg (frontier U) = 0
  small : c.avg.real U < ε
  forced : ∀ H y, dual c .rigid H y → H ∈ R
  recovery : ∀ H ∈ R, ∃ y, dual c .rigid H y ∧
    (∀ x ∉ U, y x = H) ∧ (∫ x, ‖y x - H‖ ^ 2 ∂c.avg) ≤ ε * ‖H‖ ^ 2

/-- The full subspace requirement for singular targets of intermediate rank. -/
def RigidContact : Prop :=
  ∀ d : ℕ, dimOK d → ∀ R : Submodule ℝ (V d), R ≠ ⊥ → R ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → ∃ c U, Contact R ε c U

/-- The one-stress specialization consumed by the joint-closure argument. -/
def RigidReleaseContact : Prop :=
  ∀ d : ℕ, dimOK d → ∀ e : V d, ‖e‖ = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ c U, Contact (Submodule.span ℝ {e})ᗮ ε c U

theorem RigidContact.release (h : RigidContact) : RigidReleaseContact := by
  intro d hd e he
  apply h d hd
  · intro hb
    have ht : Submodule.span ℝ {e} = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hb
    have hp : 2 ≤ d := by rcases hd with rfl | rfl <;> decide
    obtain ⟨F,hF,hne⟩ := exists_shear hp
    have hs (x : V d) : x ∈ Submodule.span ℝ {e} := by rw [ht]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hs (eye d))
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (hs F)
    have hb' : b ≠ 0 := by rintro rfl; exact hne (by simpa using hb.symm)
    rw [← eye_inner, ← hb, real_inner_smul_right] at hF
    have ho := (mul_eq_zero.mp hF).resolve_left hb'
    have hid : ⟪eye d,eye d⟫_ℝ = 0 := by
      calc
        _ = ⟪eye d,a • e⟫_ℝ := by rw [ha]
        _ = 0 := by erw [real_inner_smul_right (eye d) e a, ho, mul_zero]
    rw [eye_inner, trace_eye] at hid
    have : d = 0 := by exact_mod_cast hid
    omega
  · intro ht
    have hz := Submodule.span_singleton_eq_bot.mp (Submodule.orthogonal_eq_top_iff _ |>.mp ht)
    simp [hz] at he

end Milton.P8
