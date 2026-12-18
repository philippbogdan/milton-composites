import Milton.P9.PlanarResponse
import Milton.P9.PlanarVertex

/-! Exact axial profiles for the oblique bundles. On a fixed tile only
the two centers of its lane enter the staircase curvature. The extra
vertex correction uses the same centers in the last negative lane. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

theorem Lane.stairs_second {F : ℝ → ℝ} (h : Lane F) (k : ℕ) {t : ℝ}
    (hl : -1/8 ≤ t-k) (hr : t-k ≤ 9/8) :
    deriv (deriv (stairs F)) t = deriv (deriv F) (t-k) := by
  have hg : stairs F =ᶠ[𝓝 t] fun u => k*u-(k:ℝ)^2/2 + F (u-k) := by
    have hc : Continuous (fun u : ℝ => u-k) := continuous_id.sub continuous_const
    filter_upwards [(hc.tendsto t).eventually
      (Ioo_mem_nhds (show -1/6 < t-k by linarith) (show t-k < 7/6 by linarith))] with u hu
    have hu' : -1/6 ≤ u-↑(k:ℤ) ∧ u-↑(k:ℤ) ≤ 7/6 := by
      push_cast
      exact ⟨hu.1.le,hu.2.le⟩
    simpa only [Int.cast_natCast] using h.stairs_formula k hu'.1 hu'.2
  have hd : deriv (fun u : ℝ => k*u-(k:ℝ)^2/2 + F (u-k)) =
      fun u => k + deriv F (u-k) := by
    funext u
    have hh := ((((hasDerivAt_id' u).const_mul (k:ℝ)).sub_const ((k:ℝ)^2/2)).add
      (((h.smooth.differentiable (by simp) _).hasDerivAt).comp u
        ((hasDerivAt_id' u).sub_const (k:ℝ)))).deriv
    simp only [Function.comp_def,mul_one] at hh
    exact hh
  rw [hg.deriv.deriv_eq,hd]
  have hh := ((((smooth_deriv h.smooth).differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const (k:ℝ))).const_add (k:ℝ)).deriv
  simpa only [Function.comp_def,mul_one] using hh

theorem shifted_second {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (c t : ℝ) :
    deriv (deriv (fun u => F (u-c))) t = deriv (deriv F) (t-c) := by
  have hd : deriv (fun u => F (u-c)) = fun u => deriv F (u-c) := by
    funext u
    simpa only [Function.comp_def,mul_one] using
      ((h.differentiable (by simp) _).hasDerivAt.comp u ((hasDerivAt_id' u).sub_const c)).deriv
  rw [hd]
  simpa only [Function.comp_def,mul_one] using
    (((smooth_deriv h).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const c)).deriv

theorem combination_second {F G : ℝ → ℝ} (hf : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ G) (a b t : ℝ) :
    deriv (deriv (fun u => a*F u - b*G u)) t =
      a*deriv (deriv F) t - b*deriv (deriv G) t := by
  have hd : deriv (fun u => a*F u - b*G u) = fun u => a*deriv F u-b*deriv G u := by
    funext u
    exact (((hf.differentiable (by simp) u).hasDerivAt.const_mul a).sub
      ((hg.differentiable (by simp) u).hasDerivAt.const_mul b)).deriv
  rw [hd]
  exact ((((smooth_deriv hf).differentiable (by simp) t).hasDerivAt.const_mul a).sub
    (((smooth_deriv hg).differentiable (by simp) t).hasDerivAt.const_mul b)).deriv

namespace Diag.Potential
variable (g : Size) (e : Pt) (T : V 2) (i : I)

def relay (σ β : Bool) (t : ℝ) := load g e T i σ * stairs (lane g σ) t -
  (if σ then fixup g e T i β else 0) * adjust g (t-g.M)

theorem relay_smooth (σ β : Bool) : ContDiff ℝ ∞ (relay g e T i σ β) :=
  (contDiff_const.mul (lane_ok g σ).stairs_smooth).sub
    (contDiff_const.mul ((adjust_smooth g).comp (contDiff_id.sub contDiff_const)))

theorem via_airy (β : Bool) (x : Pt) :
    airy (via g e T i β) x =
    ∑ σ : Bool, deriv (deriv (relay g e T i σ β)) (path g e i σ β x) •
      axisStress i (slope g e i σ β) := by
  have he : via g e T i β = fun y =>
      relay g e T i true β (path g e i true β y) +
      relay g e T i false β (path g e i false β y) := by
    funext y
    simp [via,relay]
    ring
  have h (σ : Bool) : ContDiff ℝ ∞
      (fun y => relay g e T i σ β (path g e i σ β y)) :=
    (relay_smooth _ _ _ _ _ _).comp (path_smooth _ _ _ _ _)
  rw [he,airy_add (h _) (h _),Fintype.sum_bool]
  unfold path
  rw [airy_ridge _ _ (relay_smooth _ _ _ _ _ _),airy_ridge _ _ (relay_smooth _ _ _ _ _ _)]

def obliqueWeight (k : Fin g.n) (β σ u : Bool) : ℝ :=
  load g e T i σ * weights g.ρ (center σ) 1 (-1/2) u -
  if k.val+1 = g.n ∧ σ = true then
    fixup g e T i β * weights g.ρ (fun v => center true v-1) 1 0 u
  else 0

theorem adjust_second (k : Fin g.n) {t : ℝ} (hr : t-k.val ≤ 9/8) :
    deriv (deriv (adjust g)) (t-g.M) =
      if k.val+1 = g.n then ∑ u, weights g.ρ (fun v => center true v - 1) 1 0 u *
        density ((t-k.val-center true u)/g.ρ) else 0 := by
  split
  · next hk =>
      have he : g.M = k.val+1 := by unfold Size.M; exact_mod_cast hk.symm
      rw [adjust,signed_second g.rpos (fun v => center true v-1),he]
      apply Finset.sum_congr rfl
      intro u _
      rw [show t - ((k.val:ℝ)+1) - (center true u-1) = t-k.val-center true u by ring]
  · next hk =>
      have hl : (k.val:ℝ)+2 ≤ g.M := by
        unfold Size.M
        exact_mod_cast (show k.val+2 ≤ g.n by omega)
      have hg : adjust g =ᶠ[𝓝 (t-g.M)] fun _ => 0 :=
        (gt_mem_nhds (show t-g.M < -3/10 by linarith)).mono fun _ h => adjust_low _ h.le
      rw [hg.deriv.deriv_eq]
      simp

theorem relay_second (k : Fin g.n) (σ β : Bool) {t : ℝ}
    (hl : -1/8 ≤ t-k.val) (hr : t-k.val ≤ 9/8) :
    deriv (deriv (relay g e T i σ β)) t =
      ∑ u, obliqueWeight g e T i k β σ u * density ((t-k.val-center σ u)/g.ρ) := by
  have ha : ContDiff ℝ ∞ (fun u => adjust g (u-g.M)) :=
    (adjust_smooth g).comp (contDiff_id.sub contDiff_const)
  unfold relay
  rw [combination_second (lane_ok g σ).stairs_smooth ha,shifted_second (adjust_smooth g),
    (lane_ok g σ).stairs_second k.val hl hr,adjust_second g k hr,
    lane,signed_second g.rpos (center σ)]
  by_cases hk : k.val+1 = g.n <;> cases σ <;>
    simp [obliqueWeight,hk] <;> ring

end Diag.Potential
end Milton.P9.Planar
