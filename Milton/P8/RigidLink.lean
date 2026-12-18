import Milton.P8.RigidLinkRecover
import Milton.P8.RigidLinkForce

/-!
The axial component need only be nonzero. Scaling the bar direction
does not change its reading. Thus the same templates cover every
direction in the subspace construction.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory

variable {d : ℕ} {L : Lattice d} {q b : X d} {s : Set (X d)}

theorem Template.unscale {a : ℝ} (ha : a ≠ 0) (h : Template L q (a • b) s) :
    Template L q b s := by
  refine ⟨h.compact,h.regular,h.thin,?_,?_⟩
  · intro u hu
    obtain ⟨m,n,hm,hn,h₁,h₂⟩ := h.force u hu
    simp only [map_smul,smul_dotProduct,smul_eq_mul] at h₁ h₂
    exact ⟨m,n,hm,hn,mul_left_cancel₀ ha h₁,mul_left_cancel₀ ha h₂⟩
  · intro H A hA hv
    apply h.recover H A hA
    rw [map_smul,smul_dotProduct,hv,smul_zero]

theorem step_axis [NeZero d] (i : Dir d) : step i (axis i) = 1 := by
  cases i <;> simp [step,axis]

theorem step_norm (i : Dir d) : ‖step i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  cases i with
  | none => simp [step]
  | some i =>
    by_cases h : k = i <;> simp [step,h]

theorem templates (d : ℕ) [NeZero d] (hd : dimOK d) : Templates d := by
  intro L i b hb
  let w := (b (axis i))⁻¹ • b
  have hw : w (axis i) = 1 := inv_mul_cancel₀ hb
  obtain ⟨P,hq,hb',-⟩ := specs_exists (step_axis i) (step_norm i) hw
  refine ⟨P.support,Template.unscale (inv_ne_zero hb) ?_⟩
  change Template L (step i) w P.support
  rw [← hq,← hb']
  exact ⟨P.support_compact,P.support_regular,P.support_thin,P.deduced hd,P.realized⟩

end Milton.P8.Rigid
