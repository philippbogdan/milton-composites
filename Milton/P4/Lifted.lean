import Milton.P4.Matched
import Milton.P4.LiftBounds

/-!
# Lifting the small eigenvalue

Within the small cone the determinant error is below the prescribed
accuracy. Outside it the positive lift absorbs the whole error. This
also gives a lower bound of order four on the gluing annulus.
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Matrix
open Potential
open scoped Matrix.Norms.Frobenius

/-- Conditions used directly in the finite local selection, retaining
the ordered frame also for the exact-matching case. -/
def Inner (A : Mat) (q κ α η : ℝ) : Prop :=
  |q| ≤ 1/16 ∧
    ∃ d : Fin 3 → Vec, Frame d ∧ ∃ g : Vec, Monotone g ∧ A = spectral d g ∧
      (∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2) ∧
      (∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2) ∧
      (q ≤ 0 → 4*q ≤ stresses α g 0 ∧ stresses α g 0 ≤ q/4 ∧
        |g 0 - κ * stresses α g 0| ≤ η) ∧
      (0 < q → q/8 ≤ stresses α g 0 ∧ stresses α g 0 ≤ 4*q ∧
        κ * stresses α g 0 + slope*q^2 - η ≤ g 0)

def accuracy (m : ℕ) (D E δ : ℝ) := E*D*(D*δ)^m

variable {m : ℕ} {D E κ α δ η r u q : ℝ} {A N : Mat}

private theorem far_control (hm : 5 ≤ m) (hd : 0 < δ) (hr : 0 ≤ r)
    (hD : 1 ≤ D) (hE : E ∈ Set.Icc (0:ℝ) 1)
    (h₁ : δ+r ≤ 1) (h₂ : 16*D*(δ+r) ≤ slope^3)
    (hf : δ ≤ slope*r) (hp : slope*r^2 ≤ q)
    (hu : u ≤ E*D*(δ+r)^m) :
    0 < q ∧ slope^3*r^4 ≤ slope*q^2 ∧ u ≤ slope*q^2 := by
  obtain ⟨hs,_,hs'⟩ := slope_bounds
  have hr' : 0 < r := by linarith only [hd,hf,mul_le_of_le_one_left hr hs']
  have hq : 0 < q := (by positivity : 0 < slope*r^2).trans_le hp
  have h₃ : slope^3*r^4 ≤ slope*q^2 := by
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp 2) hs.le]
  have h₄ : δ+r ≤ 2*r := by linarith only [hf,mul_le_of_le_one_left hr hs']
  have hD' : 0 ≤ D := by linarith
  refine ⟨hq,h₃,hu.trans ?_⟩
  calc
    _ ≤ D*(δ+r)^5 :=
      mul_le_mul (mul_le_of_le_one_left hD' hE.2)
        (pow_le_pow_of_le_one (by positivity) h₁ hm) (by positivity) hD'
    _ = D*(δ+r)*(δ+r)^4 := by ring
    _ ≤ D*(δ+r)*(2*r)^4 := by gcongr
    _ = 16*D*(δ+r)*r^4 := by ring
    _ ≤ slope^3*r^4 := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := h₃

private theorem near_control (hd : 0 < δ) (hr : 0 ≤ r) (hD : 1 ≤ D)
    (hD' : 1+slope⁻¹ ≤ D) (he : 0 ≤ E) (hn : slope*r ≤ δ)
    (hu : u ≤ E*D*(δ+r)^m) : u ≤ accuracy m D E δ := by
  have hs := slope_bounds.1
  have h₁ : r ≤ slope⁻¹ * δ := (le_inv_mul_iff₀ hs).mpr hn
  have h₂ : δ+r ≤ D*δ := by linarith only [h₁,mul_le_mul_of_nonneg_right hD' hd.le]
  have hD₀ : 0 ≤ D := by linarith
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _)
    (by positivity))

private theorem lift_local (hA : A.IsSymm) (hN : N.IsSymm)
    (ha : α ∈ Set.Icc (2/5:ℝ) (1/2)) (hk : κ ∈ Set.Icc (0:ℝ) (1/8))
    (hclose : ‖A - center‖ ≤ 1/20) (hq : q = (stress α A).det)
    (habs : |q| ≤ 1/16)
    (hlo : Lower N (3*slope * (max q 0)^2))
    (hhi : ‖N‖ ≤ max q 0 / 128) (hη : 0 ≤ η)
    (hdet : |(A - κ • stress α A).det| ≤ η ∨
      (0 < q ∧ |(A - κ • stress α A).det| ≤ slope*q^2))
    (hfar : δ ≤ slope*r → 0 < q ∧ slope^3*r^4 ≤ slope*q^2 ∧
      |(A - κ • stress α A).det| ≤ slope*q^2) :
    Inner (A+N) q κ α η ∧ ‖A+N‖ ≤ ‖center‖+1 ∧
      (δ ≤ slope*r → Lower (A+N) (slope^3*r^4)) := by
  have hs := slope_bounds.1
  have hb : |(stress α A).det| ≤ 1 := by rw [← hq]; linarith
  have hi := lift_eigenvalues hA hN ha hk (show 0 ≤ 3*slope by positivity)
    (abs_nonneg _) hclose (le_refl |(A - κ • stress α A).det|) hb
    (by rw [← hq]; exact hlo) (by rw [← hq]; exact hhi)
  dsimp only at hi
  rw [← hq] at hi
  obtain ⟨d,hd,g,hg,he,h₁,h₂,h₃,h₄⟩ := hi
  refine ⟨⟨habs,d,hd,g,hg,he,h₁,h₂,?_,?_⟩,?_,?_⟩
  · intro hn
    obtain ⟨h₅,h₆,h₇⟩ := h₃ hn
    exact ⟨h₅,h₆,h₇.trans (hdet.resolve_right (fun e => (not_lt.mpr hn) e.1))⟩
  · intro hp
    obtain ⟨h₅,h₆,h₇,_⟩ := h₄ hp
    have hh : 0 ≤ slope*q^2 := by positivity
    refine ⟨h₅,h₆,?_⟩
    rcases hdet with h|h
    · linarith only [h₇,h,hh]
    · linarith only [h₇,h.2,hh,hη]
  · refine (norm_add_le _ _).trans ?_
    have hn : max q 0 ≤ 1/16 := max_le ((le_abs_self q).trans habs) (by norm_num)
    linarith only [hclose,hhi,hn,norm_le_norm_sub_add A center]
  · intro hf
    obtain ⟨hp,he,hb⟩ := hfar hf
    exact (h₄ hp).2.2.2.1.mono
      (by linarith only [he,hb,show 0 ≤ slope*q^2 by positivity])

variable {f t : Vec → ℝ} {z : Vec}

theorem lifted (hm : 5 ≤ m) (hd : 0 < δ) (hD : 1 ≤ D)
    (hD' : 1+slope⁻¹ ≤ D) (hE : E ∈ Set.Icc (0:ℝ) 1)
    (ha : a^2-δ^2 ∈ Set.Icc (2/5:ℝ) (1/2)) (hk : κ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : ContDiff ℝ 2 f) (ht : ContDiff ℝ 2 t)
    (h : Matched m D E κ δ f t z)
    (h₁ : δ+‖z‖ ≤ 1) (h₂ : 16*D*(δ+‖z‖) ≤ slope^3)
    (h₃ : D*(δ+‖z‖)^2 ≤ 1/16) (h₄ : 32*D^2*(δ+‖z‖)^2 ≤ 1/128) :
    let g := f + lift t
    let G := gradientMatrix (potential+g) z
    Scaled 6 (D+32*D^3) (δ+‖z‖) g z ∧
      Inner G (t z) κ (a^2-δ^2) (accuracy m D E δ) ∧ ‖G‖ ≤ ‖center‖+1 ∧
      (δ ≤ slope*‖z‖ → Lower G (slope^3*‖z‖^4)) := by
  let A := gradientMatrix (potential+f) z
  let N := hess (lift t) z
  have hN : N.IsSymm := hess_symm (lift_smooth ht) z
  have hp : ContDiff ℝ 2 potential := potential_smooth.of_le (by simp)
  have hp' : ContDiff ℝ 2 (potential+f) := hp.add hf
  have hA : A.IsSymm := by
    change (1 + hess (potential+f) z)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_one,
      (hess_symm hp' z).eq]
    rfl
  have hv : gradientMatrix (potential+(f+lift t)) z = A+N := by
    rw [← add_assoc]
    change 1 + hess (fun y => (potential+f) y + lift t y) z = 1 + hess (potential+f) z + N
    rw [hess_add hp' (lift_smooth ht),add_assoc]
  have hc := h.control
  have hr : 0 ≤ δ+‖z‖ := by positivity
  obtain ⟨hx,hy,hn,hhi⟩ := lift_bounds ht hD hr hc.value (by simpa using hc.grad) (by simpa using hc.second)
  have ht' : Scaled 6 (32*D^3) (δ+‖z‖) (lift t) z := ⟨hx,hy,hn⟩
  have hfar := fun (h' : δ ≤ slope*‖z‖) =>
    far_control hm hd (norm_nonneg z) hD hE h₁ h₂ h' (h.positive h') h.error
  have hη : 0 ≤ accuracy m D E δ := by
    have he := hE.1
    have hD₀ : 0 < D := by linarith
    unfold accuracy
    positivity
  dsimp only
  rw [hv]
  refine ⟨h.offset.add ht' hf (lift_smooth ht), lift_local hA hN ha hk h.close h.identity
    (hc.value.trans h₃) (lift_lower ht h.lower) ?_ hη ?_ hfar⟩
  · exact hhi.trans (by linarith only [mul_le_mul_of_nonneg_right h₄ (le_max_right (t z) 0)])
  · rcases le_total (slope*‖z‖) δ with h'|h'
    · exact Or.inl (near_control hd (norm_nonneg _) hD hD' hE.1 h' h.error)
    · exact Or.inr ⟨(hfar h').1,(hfar h').2.2⟩

end Milton.P4.Patch.Profile
