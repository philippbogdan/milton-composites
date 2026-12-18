import Milton.P9.PlanarSquare
import Milton.P9.PlanarProfile
import Milton.P9.BarGeometry
import Milton.P9.BarInterior
import Milton.P9.PeriodLift

/-!
# Geometry of a planar bar

The axial and sheared transverse coordinate inequalities also test
whether a point is strictly inside the bar. The amplitude bound follows
from a bound on the full field and the common nonzero profile.
-/
noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff

def ray (i : I) (d : ℝ) := xy i 1 d
def axisStress (i : I) (d : ℝ) := sym (fun j k => ray i d j * ray i d k)
def transverse (i : I) (d : ℝ) (x : Pt) := x (perp i) - d*x i

theorem axisStress_eq (i j k : I) (d : ℝ) :
    (axisStress i d).val (j,k) = ray i d j * ray i d k := by
  change (_ + _)/2 = _
  ring

theorem axisStress_normal (i : I) (d : ℝ) : (axisStress i d).val (i,i) = 1 := by
  rw [axisStress_eq]
  simp [ray]

theorem ray_norm_le (i : I) {d B : ℝ} (hb : 1 ≤ B) (hd : |d| ≤ B) :
    ‖ray i d‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  rw [Real.norm_eq_abs]
  rcases dir_cases i j with rfl|rfl <;> simp [ray,hb,hd]

namespace Size
variable (g : Size)

def bar (i : I) (d s r : ℝ) : Bar 2 where
  i := i
  center := xy i s (r+d*s)
  b := ray i d
  normal := xy_ax _ _ _
  r := g.ρ
  pos := g.rpos

theorem point_ax (i : I) (d s r : ℝ) (z : Pt) :
    (g.bar i d s r).point z i = s + g.ρ*z i := by
  simp [Bar.point,Bar.shear,bar,ray]

theorem point_tr (i : I) (d s r : ℝ) (z : Pt) :
    (g.bar i d s r).point z (perp i) = r + d*(s+g.ρ*z i) + g.ρ*z (perp i) := by
  simp [Bar.point,Bar.shear,bar,ray]
  ring

theorem point_transverse (i : I) (d s r : ℝ) (z : Pt) :
    transverse i d ((g.bar i d s r).point z) = r + g.ρ*z (perp i) := by
  rw [transverse,point_ax,point_tr]
  ring

theorem point_profile (i : I) (d s r : ℝ) (z : Pt) :
    (g.bar i d s r).profile density z = density (z (perp i)) • axisStress i d := by
  have he : Finset.univ.erase i = {perp i} := by fin_cases i <;> decide
  simp only [Bar.profile,bar,he,Finset.prod_singleton,axisStress]

variable {g} {i : I} {d s r : ℝ} {x : Pt}

theorem region_bounds (hx : x ∈ (g.bar i d s r).region) :
    |x i - s| ≤ g.ρ ∧ |transverse i d x - r| ≤ g.ρ := by
  obtain ⟨z,hz,rfl⟩ := hx
  have h := barBox_iff.mp hz
  rw [point_ax,point_transverse,add_sub_cancel_left,add_sub_cancel_left,
    abs_mul,abs_mul,abs_of_pos g.rpos]
  exact ⟨mul_le_of_le_one_right g.rpos.le (h _),mul_le_of_le_one_right g.rpos.le (h _)⟩

theorem point_inside (hs : |x i - s| < g.ρ) (hr : |transverse i d x - r| < g.ρ) :
    x ∈ interior (g.bar i d s r).region := by
  let z := (g.bar i d s r).coord x
  have he : (g.bar i d s r).point z = x := Bar.point_coord _ _
  rw [← he] at hs hr ⊢
  rw [point_ax,add_sub_cancel_left,abs_mul,abs_of_pos g.rpos] at hs
  rw [point_transverse,add_sub_cancel_left,abs_mul,abs_of_pos g.rpos] at hr
  apply Bar.point_interior
  apply interior_barBox_iff.mpr
  intro j
  rcases dir_cases i j with hv|hv
  · rw [hv]
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) g.rpos.le
  · rw [hv]
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) g.rpos.le

theorem inside_orbit (hs : |x i - s| < g.ρ) (hr : |transverse i d x - r| < g.ρ) :
    x ∈ orbit g.L (interior (g.bar i d s r).region) :=
  subset_orbit _ _ (point_inside hs hr)

end Size

def Axial (q : Bar 2) (y : Field 2) : Prop :=
  ∃ t : ℝ, ∀ z ∈ barBox 2, y (q.point z) = t • q.profile density z

theorem Axial.smul {q : Bar 2} {y : Field 2} (h : Axial q y) (a : ℝ) :
    Axial q (fun x => a • y x) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨a*t,fun z hz => ?_⟩
  change a • y (q.point z) = _
  rw [ht z hz,smul_smul]

theorem coefficient_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : Bar 2) (H : V 2) (y : Field 2) (B : ℝ), 0 ≤ B →
      (∀ x, ‖y x‖ ≤ B*‖H‖) → Axial q y → q.axial density (C*B) H y := by
  have hn : ∃ t, density t ≠ 0 := by
    by_contra! h
    have he := density_mass
    simp [h] at he
  obtain ⟨u,hu⟩ := hn
  have h₀ := abs_pos.mpr hu
  have h₁ : |u| ≤ 1/2 := le_of_not_gt (fun h => hu (density_zero h))
  refine ⟨max 1 |density u|⁻¹,le_max_left _ _,fun q H y B hb hy h => ?_⟩
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_,ht⟩
  let z := fun _ : I => u
  have hz : z ∈ barBox 2 := barBox_iff.mpr (fun _ => h₁.trans (by norm_num))
  have he : (q.profile density z).val (q.i,q.i) = density u := by
    have hm : Finset.univ.erase q.i = {perp q.i} := by
      generalize q.i = i
      fin_cases i <;> decide
    rw [Bar.profile,hm,Finset.prod_singleton]
    change density u * ((q.b q.i*q.b q.i + q.b q.i*q.b q.i)/2) = _
    rw [q.normal]
    ring
  have hl : |(y (q.point z)).val (q.i,q.i)| ≤ B*‖H‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (y (q.point z)).val (q.i,q.i)).trans (hy _)
  rw [ht z hz] at hl
  change |t * (q.profile density z).val (q.i,q.i)| ≤ _ at hl
  rw [he,abs_mul] at hl
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [← div_eq_inv_mul,le_div_iff₀ h₀]
  exact hl

end Milton.P9.Planar
