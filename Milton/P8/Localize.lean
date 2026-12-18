import Milton.P8.SmoothCut
import Milton.Common.SmoothApprox
import Milton.Common.StressPotential
import Milton.Common.StrainCutoff

/-! The estimates for the two differential constraints are put in
identical normalized form. Only the interior of the specified patch
is used. The approximation preceding each cutoff can be arbitrarily
accurate, even when a sequence of rough corrections is needed. -/

noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
variable {d : ℕ} {c : Cell d} {q : Patch c.lattice} {p : Phase}
  {K : Set (X d)}

def ApproximateCut (c : Cell d) (p : Phase) (q : Patch c.lattice) (K : Set (X d)) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (z : Field d), primal c p 0 z → ∀ ε : ℝ, 0 < ε →
    ∃ (v g : Field d), primal c p 0 v ∧ Piece c p g ∧
      (∀ x ∈ K, g x = v (q.place x)) ∧
      (∫ x, ‖v x - z x‖ ^ 2 ∂c.avg) ≤ ε ∧
      (∫ x in openCube d, ‖g x‖ ^ 2) ≤ M * (∫ x, ‖v x‖ ^ 2 ∂c.avg)

theorem stress_approx (q : Patch c.lattice) (hc : IsCompact K) (hi : K ⊆ openCube d) :
    ApproximateCut c .rigid q K := by
  obtain ⟨M,hM,h⟩ := stress_cutoff c.lattice (hc.image q.continuous_place)
    q.isOpen_region (image_mono hi)
  refine ⟨M/q.share,div_pos hM q.share_pos,?_⟩
  intro z hz ε hε
  obtain ⟨v,hs,hp,hm,hd,he⟩ := stress_smooth_dense hz hε
  obtain ⟨τ,hτ,ht,_,hk,hz',hd',hb⟩ := h v hs hp hm hd
  refine ⟨v,τ ∘ q.place,stress_smooth c 0 hs hp hm hd,Piece.stress q hτ ht hz' hd',
    fun x hx => hk ⟨x,hx,rfl⟩,he,?_⟩
  apply (placed_bound q hτ.continuous).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hb q.share_pos.le

theorem strain_approx (q : Patch c.lattice) (hc : IsCompact K) (hi : K ⊆ openCube d) :
    ApproximateCut c .void q K := by
  obtain ⟨M,hM,h⟩ := strain_cutoff c.lattice (hc.image q.continuous_place)
    q.isOpen_region (image_mono hi)
  refine ⟨M/q.share,div_pos hM q.share_pos,?_⟩
  intro z hz ε hε
  obtain ⟨w,hw,hp,he⟩ := strain_smooth_dense hz hε
  obtain ⟨v,hv,ht,_,hk,hb⟩ := h w hw hp
  have hs : primal c .void 0 (fun x => sym (jac w x)) :=
    strain_of_gradient (weakGradient_smooth c (hw.of_le (by simp)) hp)
  refine ⟨_,_,hs,Piece.strain q hv ht,fun x hx => hk ⟨x,hx,rfl⟩,?_,?_⟩
  · simpa only [zero_add] using he
  · apply (placed_bound (τ := fun x => sym (jac v x)) q
      ((symMap d).continuous.comp (continuous_jac (hv.of_le (by simp))))).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb q.share_pos.le

theorem Piece.zero (c : Cell d) (p : Phase) : Piece c p 0 := by
  exact ⟨continuous_const,by simp,fun _ => primal_const c p 0⟩

theorem asLp_zero (c : Cell d) (p : Phase) : asLp (primal_const c p 0) = 0 :=
  Lp.ext ((asLp_ae _).trans (Lp.coeFn_zero _ _ _).symm)

theorem ApproximateCut.cuts (hh : ApproximateCut c p q K) : Cuts c p q K := by
  obtain ⟨M,hM,h⟩ := hh
  refine ⟨2 * Real.sqrt M,by positivity,fun z hz => ?_⟩
  by_cases h0 : ‖asLp hz‖ = 0
  · refine ⟨_,primal_const c p 0,_,Piece.zero c p,fun _ _ => rfl,?_,?_⟩
    · rw [asLp_zero,dist_zero_left (asLp hz),h0,mul_zero]
    · intro r
      change ‖asLp (primal_const c p 0)‖ ≤ _
      rw [h0,mul_zero]
      apply le_of_eq
      apply sq_eq_zero_iff.mp
      rw [asLp_sq]
      simp
  have hp : 0 < ‖asLp hz‖ := (norm_nonneg (asLp hz)).lt_of_ne (Ne.symm h0)
  obtain ⟨v,g,hv,hg,hk,he,hb⟩ := h z hz ((1/2 * ‖asLp hz‖)^2) (by positivity)
  have hd : dist (asLp hv) (asLp hz) ≤ (1/2) * ‖asLp hz‖ := by
    apply (sq_le_sq₀ (dist_nonneg (x := asLp hv) (y := asLp hz)) (by positivity)).mp
    rw [L2_dist_sq _ _ (asLp_ae hv) (asLp_ae hz)]
    exact he
  refine ⟨v,hv,g,hg,hk,hd,fun r => ?_⟩
  have h1 := dist_triangle (asLp hv) (asLp hz) 0
  rw [dist_zero_right (asLp hv),dist_zero_right (asLp hz)] at h1
  have hv' : ‖asLp hv‖ ≤ 2 * ‖asLp hz‖ := by linarith only [hd,h1,hp]
  apply (sq_le_sq₀ (norm_nonneg (hg.atPatch r)) (by positivity)).mp
  apply (hg.norm_sq r).trans
  apply hb.trans
  rw [← asLp_sq hv]
  calc
    _ ≤ M * (2 * ‖asLp hz‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (asLp hv)) hv' _) hM.le
    _ = _ := by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hM.le]; ring

theorem cuts (p : Phase) (q : Patch c.lattice) (hc : IsCompact K) (hi : K ⊆ openCube d) :
    Cuts c p q K := by
  cases p
  · exact (strain_approx q hc hi).cuts
  · exact (stress_approx q hc hi).cuts

end Milton.P8.Transport
