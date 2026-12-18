import Milton.P4.Balance

/-!
# Recovery of the trial estimates from one coated partition

The projection of the centered coating jump is needed only on the
retained set. Away from it we use a current corrected by a global
gradient projection.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

def jump (M : Submodule ℂ W) [M.HasOrthogonalProjection]
    (p : H) (b t : ℝ) (i : Ix) :=
  first M i + (b*t) • G.starProjection (axis i p)

def repaired (t : ℝ) (V : W) := t • rest G V

theorem repaired_sol (t : ℝ) (V : W) : repaired t V ∈ Gᗮ :=
  smul_div (Submodule.sub_starProjection_mem_orthogonal V) _

variable {M : Submodule ℂ W} [M.HasOrthogonalProjection] {b t L : ℝ}
  {V U J : W} {i : Ix}

theorem rest_smul (M : Submodule ℂ W) [M.HasOrthogonalProjection] (a : ℝ) (V : W) :
    rest M (a • V) = a • rest M V := by
  rw [rest,proj_smul,rest,smul_sub]

theorem repaired_lost (hv : V ∈ M) (ht : |t| ≤ 1/2)
    (he : ‖G.starProjection V‖ ≤ 2*b^2) : ‖rest M (repaired t V)‖ ≤ b^2 := by
  have h : rest M (rest G V) = -rest M (G.starProjection V) := by
    rw [rest,rest, map_sub, Submodule.starProjection_eq_self_iff.mpr hv, rest]
    abel
  rw [repaired, rest_smul, h, norm_smul, Real.norm_eq_abs, norm_neg]
  exact (mul_le_mul ht ((rest_norm _ _).trans he) (norm_nonneg _) (by norm_num)).trans
    (by linarith)

theorem repaired_match (hb : 0 < b) (hf : b ≤ 1) (ht : |t| ≤ 1/2) (hL : 1 ≤ L)
    (he : ‖G.starProjection V‖ ≤ 2*b^2)
    (hs : ‖V - M.starProjection U‖^2 ≤ 12*(b*t)^2*L^4) :
    ‖repaired t V - t • M.starProjection U‖ ≤ 4*L^3*b := by
  have hp : 0 < L := by linarith
  have hs' : ‖V - M.starProjection U‖ ≤ 4*b*L^2 := by
    refine le_of_sq_le_sq (hs.trans ?_) (by positivity)
    have h₁ : t^2 ≤ 1 := by nlinarith only [abs_le.mp ht]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b^2*L^4 by positivity),
      show 0 ≤ b^2*L^4 by positivity]
  rw [repaired, ← smul_sub, rest, sub_right_comm, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul ht ((norm_sub_le _ _).trans (add_le_add hs' he))
    (norm_nonneg _) (by norm_num)).trans ?_
  have h₁ : 1 ≤ L^2 := one_le_pow₀ hL
  have h₂ : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  linarith only [mul_le_mul_of_nonneg_left (hf.trans h₁) hb.le,
    mul_le_mul_of_nonneg_left h₂ hb.le, mul_nonneg hb.le (pow_nonneg hp.le 3)]

variable {q r a : ℝ} {p τ : H} {F W' : Ix → W}

theorem coated_identity (M : Submodule ℂ W) [M.HasOrthogonalProjection]
    (hb : 0 < b) (t : ℝ) (i : Ix) {Z : W}
    (hc : M.starProjection Z = (b*t) • M.starProjection (F i - W' i)) (p τ : H) :
    b • M.starProjection (candidate M b t i (drive t τ i) - t • W' i) =
      -(b*t) • M.starProjection (compatibleError F p τ i) +
      M.starProjection (Z - jump M p b t i) := by
  have hy : b • candidate M b t i (drive t τ i) =
      (b*t) • dir i - first M i + (b*t) • G.starProjection (axis i τ) := by
    rw [candidate, drive, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ hb.ne', one_smul]
  rw [← proj_smul, smul_sub, hy, compatibleError, jump, map_sub M.starProjection Z, hc]
  simp only [map_sub, map_add, proj_smul]
  module

theorem Compatible.core_error (h : Compatible b L q r a p τ F W')
    (hb : 0 < b) (hf : b ≤ 1/2) (ht : 0 < t) (ht' : t ≤ 1)
    {Z : W} (he : ‖jump M p b t i - Z‖ ≤ b^3)
    (hc : M.starProjection Z = (b*t) • M.starProjection (F i - W' i)) :
    ‖M.starProjection (candidate M b t i (drive t τ i) - t • W' i)‖ ≤ b := by
  apply le_of_mul_le_mul_left _ hb
  rw [show b * ‖M.starProjection (candidate M b t i (drive t τ i) - t • W' i)‖ =
      ‖b • M.starProjection (candidate M b t i (drive t τ i) - t • W' i)‖ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb],
    coated_identity M hb t i hc p τ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (mul_pos hb ht)]
  have h₁ := mul_le_mul_of_nonneg_left ((proj_norm M _).trans (h.err i))
    (mul_pos hb ht).le
  have h₂ := (proj_norm M _).trans ((norm_sub_rev _ _).le.trans he)
  have h₃ := mul_le_mul_of_nonneg_left ht' (pow_nonneg hb.le 3)
  have h₄ := mul_le_mul_of_nonneg_right hf (sq_nonneg b)
  linarith only [h₁,h₂,h₃,h₄]

theorem norm_corrected {U V : W} (hf : b ≤ 1)
    (hsol : ‖G.starProjection U‖ ≤ b^2)
    (hdiff : ‖G.starProjection (V-U)‖ ≤ b^3) :
    ‖G.starProjection V‖ ≤ 2*b^2 := by
  rw [map_sub] at hdiff
  have he := norm_sub_le_norm_sub_add_norm_sub (G.starProjection V) (G.starProjection U) 0
  rw [sub_zero, sub_zero] at he
  linarith only [he, hsol, hdiff, mul_le_mul_of_nonneg_left hf (sq_nonneg b)]

theorem Compatible.accurate (h : Compatible b L q r a p τ F W')
    (hb : 0 < b) (hf : b ≤ 1/2) (ht : 0 < t) (ht' : t ≤ 1/2) (hL : 1 ≤ L)
    {Z V : W}
    (he : ‖jump M p b t i - Z‖ ≤ b^3)
    (hc : M.starProjection Z = (b*t) • M.starProjection (F i - W' i))
    (hv : V ∈ M)
    (hdiff : ‖G.starProjection (V-W' i)‖ ≤ b^3)
    (hs : ‖V - M.starProjection (W' i)‖^2 ≤ 12*(b*t)^2*L^4)
    (hu : ‖rest M (W' i)‖^2 ≤ 3*b*t*L^3)
    (hd : ‖rest M (drive t τ i)‖^2 ≤ b*L + b^3) :
    Accurate M b t (4*L^3) i (drive t τ i) (W' i) (repaired t V) := by
  have ht₀ : |t| ≤ 1/2 := by rwa [abs_of_pos ht]
  have h₁ : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have h₂ : 0 < L := by linarith
  have h₃ := norm_corrected (by linarith) (h.sol i) hdiff
  have h₄ : L ≤ 4*L^3 := by linarith
  refine ⟨drive_mem _ _ _, repaired_sol _ _, (drive_size (by linarith) h.sizeT i).trans h₄,
    (h.sizeU i).trans h₄, hd.trans ?_, hu.trans ?_, h.core_error hb hf ht (by linarith) he hc,
    repaired_match hb (by linarith) ht₀ hL h₃ hs, repaired_lost hv ht₀ h₃⟩
  · have hh : b^2 ≤ L := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hb.le, mul_le_mul_of_nonneg_right h₁ hb.le,
      mul_nonneg hb.le h₂.le]
  · linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ b * L^3 by positivity),
      show 0 ≤ b * L^3 by positivity]

end Milton.P4.Spatial

