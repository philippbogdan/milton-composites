import Milton.P4.Lifted

/-!
# A fixed neighborhood for the lifted potential
-/
noncomputable section
namespace Milton.P4.Patch.Profile

open Potential
open scoped Matrix.Norms.Frobenius

private theorem enlarge {m : ℕ} {C D E κ δ : ℝ} {f q : Vec → ℝ} {z : Vec}
    (h : Matched m C E κ δ f q z) (hD : C ≤ D) (hE : 0 ≤ E) (hd : 0 < δ) :
    Matched m D E κ δ f q z :=
  ⟨h.offset.mono hD (by positivity),h.control.mono hD (by positivity),
    h.lower,h.negative,h.positive,h.close,h.identity,
    h.error.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hE) (by positivity))⟩

def collarBound (D : ℝ) := 64*(D+32*D^3)

theorem collarBound_one {D : ℝ} (hD : 1 ≤ D) : 1 ≤ collarBound D := by
  unfold collarBound
  linarith only [hD,one_le_pow₀ hD (n := 3)]

private theorem collar_estimate {D δ : ℝ} (hD : 1 ≤ D) (hd : 0 < δ)
    {z : Vec} {g : Vec → ℝ} (he : Scaled 6 (D+32*D^3) (δ+‖z‖) g z)
    (hz : δ ≤ slope*‖z‖) :
    Scaled 6 (collarBound D) ‖z‖ g z := by
  have h₀ : 0 < D := by linarith
  have h₁ : δ+‖z‖ ≤ 2*‖z‖ := by
    linarith only [hz,mul_le_of_le_one_left (norm_nonneg z) slope_bounds.2.2]
  have hh (n : ℕ) (hn : n ≤ 6) :
      (D+32*D^3)*(δ+‖z‖)^n ≤ collarBound D * ‖z‖^n := by
    have h₂ : (2:ℝ)^n ≤ 64 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans
      (by norm_num)
    calc
      _ ≤ (D+32*D^3)*(2*‖z‖)^n := by gcongr
      _ = 2^n*((D+32*D^3)*‖z‖^n) := by rw [mul_pow]; ring
      _ ≤ 64*((D+32*D^3)*‖z‖^n) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by unfold collarBound; ring
  exact ⟨he.value.trans (hh _ (by decide)), he.grad.trans (hh _ (by decide)),
    he.second.trans (hh _ (by decide))⟩

structure InnerPatch (m : ℕ) (D R E κ δ : ℝ) (g : Vec → ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  estimates : ∀ z : Vec, ‖z‖ ≤ R →
    let G := gradientMatrix (potential+g) z
    ‖G‖ ≤ ‖center‖+1 ∧
    (∃ q : ℝ, Inner G q κ (a^2-δ^2) (accuracy m D E δ) ∧
      (‖z‖ ≤ slope*δ → q ≤ -slope*δ^2)) ∧
    (δ ≤ slope*‖z‖ → Scaled 6 (collarBound D) ‖z‖ g z ∧ Lower G (slope^3*‖z‖^4))

private theorem small_radius {D R : ℝ} (hD : 1 ≤ D) (hr : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 2*r →
      x ≤ R ∧ x ≤ 1 ∧ 16*D*x ≤ slope^3 ∧ D*x^2 ≤ 1/16 ∧
      32*D^2*x^2 ≤ 1/128 := by
  have hp : 0 < D := by linarith
  have hs := slope_bounds.1
  let b := min (min R 1) (min (slope^3/(16*D)) (min ((1/16)/D) ((1/128)/(32*D^2))))
  refine ⟨b/2,by unfold b; positivity, fun x hx he => ?_⟩
  have h : x ≤ b := by linarith
  unfold b at h
  simp only [le_min_iff] at h
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃,h₄⟩ := h
  have hsq : x^2 ≤ x := pow_le_of_le_one hx h₁ (by decide)
  refine ⟨h₀,h₁,?_,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  · linarith only [(le_div_iff₀ hp).mp h₃, mul_le_mul_of_nonneg_left hsq hp.le]
  · linarith only [(le_div_iff₀ (by positivity)).mp h₄,
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ 32*D^2 by positivity)]

theorem neighborhood {m : ℕ} {C R : ℝ} (hm : 5 ≤ m) (hc : 1 ≤ C) (hr : 0 < R) :
    ∃ D r : ℝ, 1 ≤ D ∧ 0 < r ∧
      ∀ {E κ δ : ℝ} {f t : Vec → ℝ}, Germ m C R E κ δ f t →
        E ∈ Set.Icc (0:ℝ) 1 → 0 < δ → δ ≤ r → 0 < κ → κ ≤ δ^4 →
        InnerPatch m D r E κ δ (f + lift t) := by
  obtain ⟨B,R',hB,hR,_,hb⟩ := matched_neighborhood hc hr
  let D := max B (1+slope⁻¹)
  have hD : 1 ≤ D := le_max_of_le_left hB
  obtain ⟨b,hb₀,hh⟩ := small_radius hD hR
  refine ⟨D,min b (1/10),hD,by positivity,?_⟩
  intro E κ δ f t hg he hd hd' hk hk'
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hd'
  have ha : a^2-δ^2 ∈ Set.Icc (2/5:ℝ) (1/2) := by
    unfold a
    constructor <;> nlinarith
  have hk'' : κ ∈ Set.Icc (0:ℝ) (1/8) :=
    ⟨hk.le,hk'.trans ((pow_le_pow_left₀ hd.le h₁ 4).trans (by norm_num))⟩
  refine ⟨hg.smooth.add (lift_smooth hg.smoothQ),?_⟩
  intro z hz
  obtain ⟨hR',h₂,h₃,h₄,h₅⟩ := hh (δ+‖z‖) (by positivity)
    (by linarith only [h₀,(le_min_iff.mp hz).1])
  have h₆ := enlarge (hb hg hd he.1 hR') (show B ≤ D from le_max_left _ _) he.1 hd
  obtain ⟨hu,hi,hv,hl⟩ := lifted hm hd hD (le_max_right _ _) he ha hk'' hg.smooth hg.smoothQ
    h₆ h₂ h₃ h₄ h₅
  exact ⟨hv,⟨t z,hi,h₆.negative⟩,fun h => ⟨collar_estimate hD hd hu h,hl h⟩⟩

end Milton.P4.Patch.Profile
