import Milton.P4.Area
import Milton.P4.Scaling

/-!
# Choosing all scales of the physical specimen

For prescribed N, choose the determinant order 28N+60 first. The
neighborhood and all constants are then fixed. The minority fraction
is a power of the final small parameter and the coating uses exactly
that fraction.
-/

noncomputable section
namespace Milton.P4.Patch

open Filter Set Profile
open scoped Topology Matrix.Norms.Frobenius

private theorem small_parameter {d B δ₀ : ℝ} (hd : 0 < d) (hB : 1 ≤ B) (h₀ : 0 < δ₀) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 ∧ δ^4 ≤ 1/16 ∧
      3*δ^4*B ≤ d ∧ 3*δ^4*B ≤ 1/2 := by
  have hb : 0 < 3*B := by linarith
  have he : 0 < min (min δ₀ (1/16)) (min (d/(3*B)) ((1/2)/(3*B))) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with δ h h'
  change 0 < δ at h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₂
  have hδ : δ ≤ 1 := by linarith
  have hδ' : δ^4 ≤ δ := pow_le_of_le_one h.le hδ (by decide)
  have hh := mul_le_mul_of_nonneg_right hδ' hb.le
  exact ⟨h,h₃.le,hδ,hδ'.trans h₄.le,by linarith only [hh,(lt_div_iff₀ hb).mp h₅],
    by linarith only [hh,(lt_div_iff₀ hb).mp h₆]⟩

theorem geometry : GeometricInput := by
  intro N hN ε hε
  let m := 28*N+60
  obtain ⟨C,hC,hf⟩ := finite_germ m
  obtain ⟨D,B,d,δ₀,hD,hB,hd,hd',h₀,hpatch⟩ :=
    complete_patch (show 5 ≤ m by unfold m; omega) hC zero_lt_one
  let A := max D expense
  have hA : 0 < A := lt_of_lt_of_le (by linarith : 0 < D) (le_max_left _ _)
  have hL : 1 ≤ 6*B := by linarith
  have hh := scaling (show 0 < d/4 by positivity) hA hL hN hε
  obtain ⟨δ,⟨hδ,hδ₀,hδ',hk,h₁,h₂⟩,hs,hx,hx',hb,hr,ha,ht,he,he'⟩ :=
    ((small_parameter hd hB h₀).and hh).exists
  let b := δ^(14*N+20)
  obtain ⟨f,t,hg⟩ := hf δ hδ
  obtain ⟨ψ,hψ⟩ := hpatch hg ⟨zero_le_one,le_rfl⟩ hδ hδ₀ (pow_pos hδ 4) le_rfl
  have hD' : 0 < D := by linarith
  have hu : accuracy m D 1 δ ≤ tolerance b := by
    rw [accuracy,one_mul]
    have hDA : D ≤ A := le_max_left _ _
    refine le_trans ?_ he'
    unfold m
    gcongr
  have hv : 0 ≤ accuracy m D 1 δ := by unfold accuracy; positivity
  refine ⟨6*B,b,δ^14,hs,hx,hx',hb,⟨ψ,hψ.smooth,hψ.matched,δ^4,a^2-δ^2,
    d/4*δ,d/4*δ^10,A*δ^16,hr,by positivity,ha,?_,?_⟩⟩
  · exact fun z hz => mul_le_mul_of_nonneg_left (hψ.estimates z hz).1 (by norm_num)
  · exact choices hψ hd hd' hB hδ hδ' (le_max_right _ _) hv hu he hk h₁ h₂ ht

end Milton.P4.Patch
