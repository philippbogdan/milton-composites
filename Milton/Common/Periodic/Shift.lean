import Milton.Common.Periodic.Symbol
import Milton.Common.Rotation

/-! Moving an amplitude when the reciprocal vector is perturbed.
A rank-one change of coordinates takes the new vector to the old one
without any choice of orthonormal frames. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Filter Matrix
open scoped Topology

variable {d : ℕ}

theorem continuous_symArray : Continuous (sym (d := d)) := by
  unfold sym
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin d => ℝ)).comp
  exact continuous_pi fun ij => by fun_prop

theorem continuous_pullback_matrix (F : V d) : Continuous (fun R : Mat d => pullback R F) := by
  unfold pullback
  apply continuous_symArray.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fun_prop

theorem symbol_minus_iff {u : X d} {F : V d} :
    symbol .minus u F ↔ mat F *ᵥ u = 0 := by
  change (∀ i, ∑ j, F.val (i,j) * u j = 0) ↔ _
  rw [funext_iff]
  rfl

private def correctionMatrix (ν w : X d) (j : Fin d) : Mat d :=
  1 + Matrix.of fun i l => if l = j then (ν i - w i) / w j else 0

private theorem correction_action (ν w : X d) (j : Fin d) (hj : w j ≠ 0) :
    correctionMatrix ν w j *ᵥ w = ν := by
  rw [correctionMatrix, add_mulVec, one_mulVec]
  funext i
  simp [mulVec, dotProduct, ite_mul, div_mul_cancel₀ _ hj]

private theorem correction_limit {α : Type*} {l : Filter α} {ν : X d} {w : α → X d}
    (hw : Tendsto w l (𝓝 ν)) (j : Fin d) (hj : ν j ≠ 0) :
    Tendsto (fun a => correctionMatrix ν (w a) j) l (𝓝 1) := by
  have hz : Tendsto (fun a => Matrix.of (fun i l : Fin d =>
      if l = j then (ν i - w a i) / w a j else 0)) l (𝓝 (0 : Mat d)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro m
    by_cases hm : m = j
    · simpa [hm, Pi.div_def] using
        ((tendsto_const_nhds (x := ν i)).sub (tendsto_pi_nhds.mp hw i)).div
          (tendsto_pi_nhds.mp hw j) hj
    · simp [hm, tendsto_const_nhds]
  simpa only [correctionMatrix, add_zero] using (tendsto_const_nhds (x := (1 : Mat d))).add hz

/-- The target normals need only be nonzero eventually. -/
theorem symbol_tendsto {α : Type*} {l : Filter α} {ν : X d} {w : α → X d}
    {σ : Sign} {F : V d} (hν : ν ≠ 0) (hw : Tendsto w l (𝓝 ν))
    (h : symbol σ ν F) :
    ∃ G : α → V d, Tendsto G l (𝓝 F) ∧ ∀ᶠ a in l, symbol σ (w a) (G a) := by
  cases σ with
  | plus =>
    obtain ⟨v,hv⟩ := h
    let f (u : X d) := sym (fun i j => v i * u j)
    have he (u : X d) (i j : Fin d) :
        (f u).val (i,j) = (v i * u j + u i * v j) / 2 := by
      change (v i * u j + v j * u i) / 2 = _
      rw [mul_comm (v j)]
    have hF : f ν = F := Subtype.ext (PiLp.ext fun ij =>
      (he ν ij.1 ij.2).trans (hv ij.1 ij.2).symm)
    have hf : Continuous f := continuous_symArray.comp (by fun_prop)
    refine ⟨fun a => f (w a), ?_, Eventually.of_forall fun a => ⟨v, he _⟩⟩
    exact hF ▸ (hf.tendsto ν).comp hw
  | minus =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hν
    change ν j ≠ 0 at hj
    refine ⟨fun a => pullback (correctionMatrix ν (w a) j) F, ?_, ?_⟩
    · have ht := ((continuous_pullback_matrix F).tendsto 1).comp
        (correction_limit hw j hj)
      simpa only [Function.comp_def, pullback_one] using ht
    · filter_upwards [(tendsto_pi_nhds.mp hw j).eventually_ne hj] with a ha
      rw [symbol_minus_iff, mat_pullback, ← mulVec_mulVec,
        correction_action ν _ _ ha, ← mulVec_mulVec, symbol_minus_iff.mp h, mulVec_zero]

end Milton.Bounds
