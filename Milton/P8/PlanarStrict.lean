import Milton.P8.PlanarAnswer
import Milton.P8.Realize
import Milton.P8.Continuity
import Milton.P9.BarExterior

/-! The planar problem with one released strain uses only diagonal
bars in principal axes. Its exact strict construction is available
before the rank-one stress layout. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace

variable {D T : Tensor 2} {f : ℝ}

theorem planar_void_source (hD : pd D) : Tune.Source .void D := by
  have hj : StrictJoint .void D := strict_joint localTests (planar_void_short_joint hD) (Or.inl rfl) hD
  exact Tune.source_of_joint (Or.inl rfl) hD localTests (fun _ _ h h' ht hs => hj h h' ht hs)

theorem planar_normal_exterior (e : V 2) (he : e ≠ 0) :
    ExteriorAvailable .void (Submodule.span ℝ {e})ᗮ := by
  let u := ‖e‖⁻¹ • e
  have hp := norm_pos_iff.mpr he
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  obtain ⟨A,B,hab,h⟩ := P9.diagonal_bars P9.planeDiagonal hu
  apply P9.exterior_pull hab _ (h.exterior (Or.inl rfl))
  intro H
  rw [← P9.perp_stress_iff hab,Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [u,real_inner_smul_left,he]

theorem planar_strict_normal (hD : pd D) (hf : 0 < f) (hf1 : f < 1)
    (hs : strictBound .void D f T) (e : V 2) (he : e ≠ 0)
    (hR : LinearMap.range T.toLinearMap = (Submodule.span ℝ {e})ᗮ) :
    ∃ c : Cell 2, c.frac = f ∧ response c .void D T ∧ finiteInterface c := by
  obtain ⟨c,hf',hw,hi⟩ := strict_realization (Or.inl rfl) hD (planar_void_source hD)
    (moving .void hD) hf hf1 hs (by rw [hR]; exact planar_normal_exterior e he)
  exact ⟨c,hf',hw,hi rfl⟩

end Milton.P8
