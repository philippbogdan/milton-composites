import Milton.P9.Bars
import Milton.P9.Orbit

/-! A sheared bar is a compact parallelepiped. The shear is a linear
homeomorphism fixing the axial coordinate. Its translation and dilation
preserve interiors and finiteness of surface measure. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem barBox_compact (d : ℕ) : IsCompact (barBox d) := isCompact_Icc

namespace Bar
variable (q : Bar d)

def unshear (z : X d) : X d := z - z q.i • (q.b - Pi.single q.i 1)
def coord (x : X d) : X d := q.unshear (q.r⁻¹ • (x - q.center))

@[simp] theorem shear_axis (z : X d) : q.shear z q.i = z q.i := by
  simp [shear,q.normal]

@[simp] theorem unshear_axis (z : X d) : q.unshear z q.i = z q.i := by
  simp [unshear,q.normal]

@[simp] theorem unshear_shear (z : X d) : q.unshear (q.shear z) = z := by
  rw [unshear,shear_axis,shear,add_sub_cancel_right]

@[simp] theorem shear_unshear (z : X d) : q.shear (q.unshear z) = z := by
  rw [shear,unshear_axis,unshear,sub_add_cancel]

@[simp] theorem point_coord (x : X d) : q.point (q.coord x) = x := by
  rw [point,coord,shear_unshear,smul_inv_smul₀ q.pos.ne',add_sub_cancel]

@[simp] theorem coord_point (z : X d) : q.coord (q.point z) = z := by
  rw [coord,point,add_sub_cancel_left,inv_smul_smul₀ q.pos.ne',unshear_shear]

theorem smooth_point : ContDiff ℝ ∞ q.point := by
  unfold point shear
  fun_prop

theorem smooth_coord : ContDiff ℝ ∞ q.coord := by
  unfold coord unshear
  fun_prop

def homeo : X d ≃ₜ X d where
  toFun := q.point
  invFun := q.coord
  left_inv := q.coord_point
  right_inv := q.point_coord
  continuous_toFun := q.smooth_point.continuous
  continuous_invFun := q.smooth_coord.continuous

theorem compact : IsCompact q.region := (barBox_compact d).image q.smooth_point.continuous

theorem point_interior {z : X d} (hz : z ∈ interior (barBox d)) :
    q.point z ∈ interior q.region := by
  change q.homeo z ∈ interior (q.homeo '' barBox d)
  rw [← q.homeo.image_interior]
  exact ⟨z,hz,rfl⟩

theorem mem_region_iff {x : X d} : x ∈ q.region ↔ q.coord x ∈ barBox d := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [coord_point]
  · exact fun hx => ⟨_,hx,q.point_coord x⟩

end Bar

/-- An interior reference cube, with its affine expansion onto the bar box. -/
private def refPatch (d : ℕ) : Patch (standardLattice d) where
  base := fun _ => 1/4
  side := 1/2
  side_pos := by norm_num
  inside := by
    intro z hz
    rw [openPeriod_standard, mem_openCube]
    intro i
    have h0 : 0 ≤ z i := hz.1 i
    have h1 : z i ≤ 1 := hz.2 i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith

private def expandBox (d : ℕ) : X d ≃ₜ X d where
  toFun x := (4:ℝ) • x - (fun _ => 2)
  invFun x := (1/4:ℝ) • (x + (fun _ => 2))
  left_inv x := by ext; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  right_inv x := by ext; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem expandBox_apply (x : X d) :
    expandBox d x = (4:ℝ) • x - (fun _ => 2) := rfl

private theorem image_expandBox (d : ℕ) :
    expandBox d '' closedPatch (refPatch d) = barBox d := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    constructor <;> intro i <;>
      have h0 : 0 ≤ z i := hz.1 i <;>
      have h1 : z i ≤ 1 := hz.2 i <;>
      simp only [expandBox_apply,Patch.place,refPatch,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> linarith
  · intro hx
    let z := fun i => (x i + 1) / 2
    have hz : z ∈ closedCube d := by
      constructor <;> intro i <;>
        have h0 : -1 ≤ x i := hx.1 i <;>
        have h1 : x i ≤ 1 := hx.2 i <;>
        change _ ≤ _ <;> simp only [z,Pi.zero_apply] <;> linarith
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    ext i
    simp only [expandBox_apply,Patch.place,refPatch,z,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem barBox_frontier_finite (hd : dimOK d) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (barBox d)) < ⊤ := by
  rw [← image_expandBox d,← (expandBox d).image_frontier]
  apply finite_image (C := ‖(4:ℝ)‖₊) _ _ (frontier_patch_finite hd (refPatch d))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((4:ℝ) • x - _) ((4:ℝ) • y - _) ≤ _
    rw [dist_sub_right,dist_smul₀]
    exact le_rfl
  · rcases hd with rfl|rfl <;> norm_num

namespace Bar
variable (q : Bar d)

def shearLinear : X d →L[ℝ] X d :=
  ContinuousLinearMap.id ℝ (X d) +
    (ContinuousLinearMap.proj q.i).smulRight (q.b - Pi.single q.i 1)

theorem point_lipschitz : LipschitzWith (‖q.r‖₊ * ‖q.shearLinear‖₊) q.point := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [point,point,dist_add_left,dist_smul₀,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.shearLinear.lipschitzWith.dist_le_mul x y) (norm_nonneg _)

theorem frontier_finite (hd : dimOK d) (q : Bar d) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier q.region) < ⊤ := by
  change Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (q.homeo '' barBox d)) < ⊤
  rw [← q.homeo.image_frontier]
  exact finite_image q.point_lipschitz (by rcases hd with rfl|rfl <;> norm_num)
    (barBox_frontier_finite hd)

end Bar
end Milton.P9
