import Milton.P9.PlanarLineLayout
import Milton.P9.PlanarProfile
import Milton.P9.PlanarAiry

/-!
# The affine mismatch at a corner

The mismatch D is affine in the sum of the two coordinates. Two
parallel smoothed beams reproduce it beyond the corner. We subtract
them where the collars meet, with a smooth interpolation to each
collar's one-variable cutoff near its incoming edge.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff
variable (g : Size) (S : V 2)

def C (s : ℝ) := Real.smoothTransition ((s - 3*g.a)/g.a)
def ξ (s : ℝ) := Real.smoothTransition ((2*s - g.a)/g.a)
def D (x : Pt) := -η g S * g.M * (g.M/2 + x 0 + x 1)

def beamPair := combine g.ρ (center g false) (center g true) (-step S / g.M) (-step S / 2)

def cornerBase (x : Pt) := (1-C g (x 0)) * (1-C g (x 1)) * D g S x

def Z (x : Pt) := cornerBase g S x + ξ g (x 0) * ξ g (x 1) *
  (D g S x - beamPair g S (transverse 0 (-1) x) - cornerBase g S x)

theorem sm_C : ContDiff ℝ ∞ (C g) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem sm_ξ : ContDiff ℝ ∞ (ξ g) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

theorem sm_D : ContDiff ℝ ∞ (D g S) := by unfold D; fun_prop

theorem sm_beamPair : ContDiff ℝ ∞ (beamPair g S) :=
  combine_smooth _ _ _ _ _

theorem sm_Z : ContDiff ℝ ∞ (Z g S) := by
  have hc (i : I) : ContDiff ℝ ∞ (fun z : Pt => C g (z i)) :=
    (sm_C g).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Pt => z i))
  have he (i : I) : ContDiff ℝ ∞ (fun z : Pt => ξ g (z i)) :=
    (sm_ξ g).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Pt => z i))
  have hb : ContDiff ℝ ∞ (cornerBase g S) :=
    ((contDiff_const.sub (hc 0)).mul (contDiff_const.sub (hc 1))).mul (sm_D g S)
  exact hb.add (((he 0).mul (he 1)).mul (((sm_D g S).sub
    ((sm_beamPair g S).comp (transverse_smooth _ _))).sub hb))

theorem C_zero {s : ℝ} (h : s ≤ 3*g.a) : C g s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) g.pos.le)

theorem C_one {s : ℝ} (h : 4*g.a ≤ s) : C g s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ g.pos).mpr (by linarith))

theorem ξ_zero {s : ℝ} (h : s ≤ g.a/2) : ξ g s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*s-g.a ≤ 0) g.pos.le)

theorem ξ_one {s : ℝ} (h : g.a ≤ s) : ξ g s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ g.pos).mpr (by linarith))

theorem D_affine (x : Pt) :
    D g S x = (-step S / g.M) * transverse 0 (-1) x + (-step S / 2) := by
  unfold D η transverse
  rw [perp_zero]
  have hp := g.mpos
  field_simp
  ring

theorem transverse_sum (x : Pt) : transverse 0 (-1) x = x 0+x 1 := by
  rw [transverse,perp_zero]
  ring

theorem beamPair_zero (x : Pt) (h : x 0+x 1 ≤ 3*g.a) :
    beamPair g S (transverse 0 (-1) x) = 0 := by
  unfold beamPair
  rw [transverse_sum]
  apply combine_zero g.rpos <;> simp [center,Size.ρ] <;> linarith [g.pos]

theorem beamPair_full (x : Pt) (h : 4*g.a ≤ x 0+x 1) :
    beamPair g S (transverse 0 (-1) x) = D g S x := by
  unfold beamPair
  rw [D_affine,transverse_sum]
  apply combine_full g.rpos <;> simp [center,Size.ρ] <;> linarith [g.pos]

theorem Z_low (i : I) (x : Pt) (hx : x i ≤ g.a/2) :
    Z g S x = (1-C g (x (perp i))) * D g S x := by
  have hc := C_zero g (show x i ≤ 3*g.a by linarith [g.pos])
  have he := ξ_zero g hx
  fin_cases i <;> simp_all [Z,cornerBase]

theorem Z_high (i : I) (x : Pt) (hx : 4*g.a ≤ x i) : Z g S x = 0 := by
  have hc := C_one g hx
  have hb : cornerBase g S x = 0 := by
    fin_cases i <;> simp_all [cornerBase]
  by_cases ht : x (perp i) ≤ g.a/2
  · rw [Z_low g S (perp i) x ht,perp_perp,hc,sub_self,zero_mul]
  have hh : 4*g.a ≤ x 0+x 1 := by
    rcases dir_cases 0 i with rfl|rfl <;> simp only [perp_zero,perp_one] at hx ht <;>
      linarith [g.pos]
  rw [Z,hb,beamPair_full g S x hh]
  ring

end Milton.P9.Planar.Single
