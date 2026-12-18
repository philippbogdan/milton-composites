import Milton.P4.Isotropy
import Milton.P4.Taylor

/-!
# Quadratic trials at high contrast

Use the conductivity χ+d with d=b/c. The original cell coefficient is
scaled by d. Both energy estimates hold with trial fields in the actual
periodic gradient space. The error is split so that only the part on
the phase of conductivity d needs the factor 1/d.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

theorem real_pair (u v : W) : ⟪u,v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  have h := norm_sub_sq (𝕜 := ℂ) u v
  rw [RCLike.re_eq_complex_re] at h
  linarith only [h, norm_sub_sq_real u v]

theorem normal {u v : W} (hu : u ∈ G) (hv : v ∈ Gᗮ) : ⟪u,v⟫_ℝ = 0 := by
  rw [real_pair, (G.mem_orthogonal _).mp hv _ hu]
  rfl

theorem smul_grad {u : W} (hu : u ∈ G) (a : ℝ) : a • u ∈ G := by
  exact G.smul_of_tower_mem a hu

theorem smul_div {u : W} (hu : u ∈ Gᗮ) (a : ℝ) : a • u ∈ Gᗮ := by
  exact Gᗮ.smul_of_tower_mem a hu

variable (M : Submodule ℂ W) [M.HasOrthogonalProjection]

theorem proj_pair (u v : W) :
    ⟪M.starProjection u,v⟫_ℝ = ⟪u,M.starProjection v⟫_ℝ := by
  rw [real_pair, real_pair, M.inner_starProjection_left_eq_right]

theorem proj_twice (u : W) : M.starProjection (M.starProjection u) = M.starProjection u :=
  Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem u)

theorem proj_sq (u : W) : ⟪u, M.starProjection u⟫_ℝ = ‖M.starProjection u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, proj_pair, proj_twice]

theorem proj_smul (a : ℝ) (u : W) :
    M.starProjection (a • u) = a • M.starProjection u := by
  exact M.starProjection.map_smul_of_tower a u

theorem sq_smul (a : ℝ) (u : W) : ‖a • u‖^2 = a^2 * ‖u‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

def flux (d : ℝ) (u : W) := d • u + M.starProjection u

def power (d : ℝ) (u : W) : ℝ := d * ‖u‖^2 + ‖M.starProjection u‖^2

theorem inner_flux (d : ℝ) (u : W) : ⟪u, flux M d u⟫_ℝ = power M d u := by
  rw [flux, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, proj_sq]
  rfl

theorem power_sub (d : ℝ) (u v : W) :
    power M d (u-v) = power M d u + power M d v - 2 * ⟪u,flux M d v⟫_ℝ := by
  simp only [power, map_sub, norm_sub_sq_real, flux, inner_add_right, real_inner_smul_right,
    proj_pair, proj_twice]
  ring

/-- Two completed squares, with no lower bound required on d other than positivity. -/
theorem square_bound {d : ℝ} (hd : 0 < d) (u R : W) :
    2 * ⟪u, R⟫_ℝ ≤ power M d u + ‖R‖^2 + ‖R - M.starProjection R‖^2 / d := by
  have h₁ := sq_nonneg ‖M.starProjection u - R‖
  have h₂ := div_nonneg (sq_nonneg ‖d • u - (R - M.starProjection R)‖) hd.le
  rw [norm_sub_sq_real, proj_pair] at h₁
  rw [norm_sub_sq_real (d • u), sq_smul, real_inner_smul_left, inner_sub_right] at h₂
  apply le_of_sub_nonneg
  refine le_trans (add_nonneg h₁ h₂) ?_
  unfold power
  apply le_of_eq
  field_simp
  ring

/-- Trial and exact solutions have the same mean electric loading. -/
theorem bounds {d : ℝ} (hd : 0 < d) {u v : W} (he : u-v ∈ G)
    (hj : flux M d v ∈ Gᗮ) (F : W) (hF : F ∈ Gᗮ) :
    let R := flux M d u - F
    power M d v ≤ power M d u ∧
    power M d u ≤ power M d v + ‖R‖^2 + ‖R - M.starProjection R‖^2 / d := by
  have hh : power M d (u-v) = power M d u - power M d v := by
    have hw := normal he hj
    rw [inner_sub_left, inner_flux] at hw
    rw [power_sub]
    linarith only [hw]
  have hp : 0 ≤ power M d (u-v) := by unfold power; positivity
  have hw : ⟪u-v, flux M d u - F⟫_ℝ = power M d (u-v) := by
    rw [inner_sub_right, normal he hF, sub_zero]
    have hdiff : flux M d u = flux M d (u-v) + flux M d v := by
      simp only [flux, map_sub, smul_sub]
      abel
    rw [hdiff, inner_add_right, normal he hj, add_zero, inner_flux]
  have hk := square_bound M hd (u-v) (flux M d u - F)
  rw [hw] at hk
  dsimp only
  constructor <;> linarith only [hh, hp, hk]


theorem ofReal_smul (a : ℝ) (v : W) : (a : ℂ) • v = a • v := Complex.coe_smul _ _

theorem trial {S : Set T} [Fact (MeasurableSet S)] {K : Ratio → ℝ}
    (hk : specimen S K) {d : ℝ} (hd : 0 < d)
    (z : Ratio) (hz : d * (z.val-1) = 1) (a : ℝ) (i : Ix) (u : W)
    (he : u - a • load (basis i) ∈ G) (F : W) (hF : F ∈ Gᗮ) :
    let R := flux (phase S) d u - F
    a^2 * (d * K z) ≤ power (phase S) d u ∧
    power (phase S) d u ≤ a^2 * (d * K z) + ‖R‖^2 +
      ‖R - (phase S).starProjection R‖^2 / d := by
  obtain ⟨E,J,h,hj⟩ := hk.2.2.2 z (basis i)
  have hw : ⟪E,J⟫_ℝ = K z := by
    have h1 := normal h.1 h.2.1
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [h1, real_pair, load_basis, ← mean_inner, hj]
    simp
  have hJ : flux (phase S) d (a • E) = a • d • J := by
    rw [fieldLaw_eq h.2.2, fieldLaw, flux, proj_smul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ofReal_smul, smul_add d, smul_smul d (z.val-1), hz, one_smul,
      smul_add a, smul_comm a d]
  have ht : power (phase S) d (a • E) = a^2 * (d * K z) := by
    rw [← inner_flux, hJ, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hw]
    ring
  have hg : u - a • E ∈ G := by
    convert G.sub_mem he (smul_grad h.1 a) using 1
    rw [smul_sub]
    abel
  have hdiv : flux (phase S) d (a • E) ∈ Gᗮ := by
    rw [hJ]
    exact smul_div (smul_div h.2.1 _) _
  rw [← ht]
  exact bounds _ hd hg hdiv _ hF

end Milton.P4.Spatial
