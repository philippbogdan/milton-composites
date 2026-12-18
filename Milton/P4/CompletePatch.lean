import Milton.P4.Neighborhood
import Milton.P4.Background
import Milton.P4.ProfileStress
import Milton.P4.Glue

/-!
# A global periodic potential with uniform interior and exterior estimates

The gluing radius and all exterior bounds are fixed before the small
parameter is chosen. Only the error coefficient changes between the
finite-order and exact determinant constructions.
-/
noncomputable section
namespace Milton.P4.Patch.Profile

open Potential
open scoped Matrix.Norms.Frobenius

def Exterior (A : Mat) (α d B : ℝ) : Prop :=
  Lower A d ∧ Lower (stress α A) d ∧ ‖stress α A‖ ≤ B

structure Complete (B d δ κ η : ℝ) (ψ : Vec → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  matched : Match ψ
  estimates : ∀ z ∈ cube,
    let G := gradientMatrix ψ z
    let α := a^2-δ^2
    ‖G‖ ≤ B ∧
      ((d*δ ≤ ‖z‖ ∧ Exterior G α d B) ∨
       ∃ q : ℝ, Inner G q κ α η ∧ (‖z‖ < d*δ → q ≤ -d*δ^2))

private def collar := min (c^2/1000) (slope^3)

private theorem collar_pos : 0 < collar := by
  have hs := slope_bounds.1
  have hc := c_pos
  unfold collar
  positivity

private theorem exterior_matrix {z : Vec} (hz : z ∈ cube) :
    Lower (gradientMatrix potential z) (collar*‖z‖^4) := by
  have h : collar ≤ c^2/320 := by
    exact (min_le_left _ _).trans (by linarith only [sq_nonneg c])
  exact (matrix_lower hz).mono (mul_le_mul_of_nonneg_right h (by positivity))

private theorem exterior_stress {z : Vec} (hz : z ∈ cube) :
    Lower (stress (a^2) (gradientMatrix potential z)) (collar*‖z‖^2) :=
  (stress_lower hz).mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

theorem complete_patch {m : ℕ} {C R : ℝ} (hm : 5 ≤ m) (hc : 1 ≤ C) (hr : 0 < R) :
    ∃ D B d δ₀ : ℝ, 1 ≤ D ∧ 1 ≤ B ∧ 0 < d ∧ d ≤ 1 ∧ 0 < δ₀ ∧
      ∀ {E κ δ : ℝ} {f t : Vec → ℝ}, Germ m C R E κ δ f t →
        E ∈ Set.Icc (0:ℝ) 1 → 0 < δ → δ ≤ δ₀ → 0 < κ → κ ≤ δ^4 →
        ∃ ψ : Vec → ℝ, Complete B d δ κ (accuracy m D E δ) ψ := by
  obtain ⟨D,b,hD,hb,hpatch⟩ := neighborhood hm hc hr
  have hp : ContDiff ℝ 2 potential := potential_smooth.of_le (by simp)
  obtain ⟨r,B,k,hr,hrb,hB,hk,hg⟩ := glue hp match_potential collar_pos
    (collarBound_one hD) hb (fun _ h => exterior_matrix h) (fun _ h => exterior_stress h)
  let L := max B (‖center‖+1)
  let d := min k slope
  let δ₀ := min (min b (slope*r)) (min k 1)
  obtain ⟨hs,_,hs'⟩ := slope_bounds
  have hds : d ≤ slope := min_le_right _ _
  have hd₁ := hds.trans hs'
  have hBL : B ≤ L := le_max_left _ _
  refine ⟨D,L,d,δ₀,hD,hB.trans hBL,by unfold d; positivity,hd₁,
    by unfold δ₀; positivity,?_⟩
  intro E κ δ f t h he hd hd' hκ hκ'
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (show (δ ≤ b ∧ δ ≤ slope*r) ∧ δ ≤ k ∧ δ ≤ 1 by
    simpa only [δ₀,le_min_iff] using hd')
  have hi := hpatch h he hd h₁ hκ hκ'
  have hα : |a^2-δ^2 - a^2| ≤ k := by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_of_le_one hd.le h₄ (by decide)).trans h₃
  have htr (z : Vec) (_ : z ∈ cube) (hz : r ≤ ‖z‖) (hu : ‖z‖ ≤ b) :
      let g := f + lift t
      |g z| ≤ collarBound D * ‖z‖^6 ∧ ‖fderiv ℝ g z‖ ≤ collarBound D * ‖z‖^5 ∧
        ‖hess g z‖ ≤ collarBound D * ‖z‖^4 ∧
        Lower (gradientMatrix (potential+g) z) (collar * ‖z‖^4) := by
    obtain ⟨ht,hl⟩ := (hi.estimates z hu).2.2
      (h₂.trans (mul_le_mul_of_nonneg_left hz hs.le))
    exact ⟨ht.value,ht.grad,ht.second,hl.mono
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))⟩
  obtain ⟨ψ,hψ,hm,hin,hout⟩ := hg (f+lift t) (a^2-δ^2) hi.smooth hα htr
  refine ⟨ψ,hψ,hm,?_⟩
  intro z hz
  dsimp only
  rcases lt_or_ge ‖z‖ r with hlow|hhigh
  · rw [hin z hz hlow]
    obtain ⟨hG,⟨q,hq,hneg⟩,_⟩ := hi.estimates z (hlow.trans hrb).le
    refine ⟨hG.trans (le_max_right _ _),Or.inr ⟨q,hq,fun hx => ?_⟩⟩
    exact (hneg (hx.le.trans (mul_le_mul_of_nonneg_right hds hd.le))).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg hds) (sq_nonneg _))
  · obtain ⟨hG,hl,hs₀,hu⟩ := hout z hz hhigh
    have hδr : d*δ ≤ ‖z‖ := (mul_le_of_le_one_left hd.le hd₁).trans
      (h₂.trans ((mul_le_of_le_one_left hr.le hs').trans hhigh))
    exact ⟨hG.trans hBL,Or.inl ⟨hδr,hl.mono (min_le_left _ _),
      hs₀.mono (min_le_left _ _),hu.trans hBL⟩⟩

end Milton.P4.Patch.Profile
