import Milton.P11.Hex
import Milton.Common.PartialDeriv

/-! Frames and faces of the regular hexagon. Tangential
coordinates are scaled by √3 so all vertex positions are rational. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Set
open scoped ContDiff

abbrev Axis := Fin 3
abbrev Face := Axis × Bool

def ca : Axis → ℝ := ![1,-1/2,-1/2]
def da : Axis → ℝ := ![0,1/2,-1/2]
def dir (a : Bool) : ℝ := if a then 1 else -1

theorem dir_cases (a : Bool) : dir a = 1 ∨ dir a = -1 := by cases a <;> simp [dir]
@[simp] theorem dir_sq (a : Bool) : dir a^2 = 1 := by cases a <;> norm_num [dir]
@[simp] theorem dir_flip (a : Bool) : dir (!a) = -dir a := by cases a <;> simp [dir]
@[simp] theorem abs_dir (a : Bool) : |dir a| = 1 := by cases a <;> simp [dir]
theorem unit_axis (i : Axis) : ca i ^ 2 + 3 * da i ^ 2 = 1 := by
  fin_cases i <;> norm_num [ca,da]

def horiz (z : X 2) : ℝ := z 0
def vert (z : X 2) : ℝ := Real.sqrt 3 * z 1
def u (i : Axis) (z : X 2) := ca i * horiz z + da i * vert z
def v (i : Axis) (z : X 2) := -3 * da i * horiz z + ca i * vert z
def normal (i : Axis) : X 2 := ![ca i,Real.sqrt 3 * da i]

/-- Signed distance to the face plane, positive toward the exterior. -/
def distFace (e : Face) (z : X 2) := dir e.2 * u e.1 z - 1
def offset (e : Face) (z : X 2) := u e.1 z - dir e.2
def along (e : Face) (z : X 2) := v e.1 z

def axisCoord (ε : ℝ) (e : Face) (z : X 2) :=
  offset e z + ε * along e z

def crossCoord (ε : ℝ) (e : Face) (z : X 2) :=
  along e z - 3*ε*offset e z

def B (ε : ℝ) (i : Axis) : X 2 :=
  ![ca i - 3*ε*da i,Real.sqrt 3*(da i + ε*ca i)]

def R (ε : ℝ) (i : Axis) : X 2 :=
  ![-3*(da i + ε*ca i),Real.sqrt 3*(ca i - 3*ε*da i)]

theorem ortho (ε : ℝ) (i : Axis) :
    B ε i 0 * R ε i 0 + B ε i 1 * R ε i 1 = 0 := by
  simp [B,R]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem cross_size (ε : ℝ) (i : Axis) : R ε i 0 ^ 2 + R ε i 1 ^ 2 =
    3*((B ε i 0)^2 + (B ε i 1)^2) := by
  simp [B,R]
  ring_nf
  rw [sqrt3_sq]
  ring

@[fun_prop] theorem u_smooth (i : Axis) : ContDiff ℝ ∞ (u i) := by
  unfold u horiz vert
  fun_prop

@[fun_prop] theorem v_smooth (i : Axis) : ContDiff ℝ ∞ (v i) := by
  unfold v horiz vert
  fun_prop

@[fun_prop] theorem distFace_smooth (e : Face) : ContDiff ℝ ∞ (distFace e) :=
  (contDiff_const.mul (u_smooth _)).sub contDiff_const

@[fun_prop] theorem offset_smooth (e : Face) : ContDiff ℝ ∞ (offset e) :=
  (u_smooth _).sub contDiff_const

@[fun_prop] theorem along_smooth (e : Face) : ContDiff ℝ ∞ (along e) := v_smooth _

@[fun_prop] theorem axis_smooth (ε : ℝ) (e : Face) : ContDiff ℝ ∞ (axisCoord ε e) :=
  (offset_smooth e).add (contDiff_const.mul (along_smooth e))

@[fun_prop] theorem cross_smooth (ε : ℝ) (e : Face) : ContDiff ℝ ∞ (crossCoord ε e) :=
  (along_smooth e).sub (contDiff_const.mul (offset_smooth e))

@[fun_prop] theorem u_cont (i : Axis) : Continuous (u i) := (u_smooth i).continuous
@[fun_prop] theorem v_cont (i : Axis) : Continuous (v i) := (v_smooth i).continuous
@[fun_prop] theorem distFace_cont (e : Face) : Continuous (distFace e) :=
  (distFace_smooth e).continuous
@[fun_prop] theorem along_cont (e : Face) : Continuous (along e) :=
  (along_smooth e).continuous
@[fun_prop] theorem axis_cont (ε : ℝ) (e : Face) : Continuous (axisCoord ε e) :=
  (axis_smooth ε e).continuous
@[fun_prop] theorem cross_cont (ε : ℝ) (e : Face) : Continuous (crossCoord ε e) :=
  (cross_smooth ε e).continuous

theorem horiz_partial (j : Fin 2) (z : X 2) :
    partialX j horiz z = if j = 0 then 1 else 0 := by
  have h : fderiv ℝ horiz z = ContinuousLinearMap.proj 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.fderiv
  unfold partialX
  rw [h]
  fin_cases j <;> simp

theorem vert_partial (j : Fin 2) (z : X 2) :
    partialX j vert z = if j = 1 then Real.sqrt 3 else 0 := by
  let L : X 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h : fderiv ℝ vert z = Real.sqrt 3 • L :=
    (Real.sqrt 3 • L).hasFDerivAt.fderiv
  unfold partialX
  rw [h]
  fin_cases j <;> simp [L]

theorem u_partial (i : Axis) (j : Fin 2) (z : X 2) :
    partialX j (u i) z = normal i j := by
  have h : ContDiff ℝ ∞ horiz := by unfold horiz; fun_prop
  have k : ContDiff ℝ ∞ vert := by unfold vert; fun_prop
  unfold u
  rw [partialX_add (contDiff_const.mul h) (contDiff_const.mul k),
    partialX_mul contDiff_const h, partialX_mul contDiff_const k,
    partialX_const, partialX_const, horiz_partial, vert_partial]
  fin_cases j <;> simp [normal,mul_comm]

theorem v_partial (i : Axis) (j : Fin 2) (z : X 2) :
    partialX j (v i) z = ![-3*da i,Real.sqrt 3*ca i] j := by
  have h : ContDiff ℝ ∞ horiz := by unfold horiz; fun_prop
  have k : ContDiff ℝ ∞ vert := by unfold vert; fun_prop
  unfold v
  rw [partialX_add (contDiff_const.mul h) (contDiff_const.mul k),
    partialX_mul contDiff_const h, partialX_mul contDiff_const k,
    partialX_const, partialX_const, horiz_partial, vert_partial]
  fin_cases j <;> simp [mul_comm]

theorem offset_partial (e : Face) (j : Fin 2) (z : X 2) :
    partialX j (offset e) z = normal e.1 j := by
  unfold offset
  rw [partialX_sub (u_smooth _) contDiff_const, partialX_const, sub_zero, u_partial]

theorem axis_partial (ε : ℝ) (e : Face) (j : Fin 2) (z : X 2) :
    partialX j (axisCoord ε e) z = B ε e.1 j := by
  unfold axisCoord
  rw [partialX_add (offset_smooth _) (contDiff_const.mul (along_smooth _)),
    partialX_mul contDiff_const (along_smooth _), partialX_const, offset_partial]
  unfold along
  rw [v_partial]
  fin_cases j <;> simp [B,normal] <;> ring

theorem cross_partial (ε : ℝ) (e : Face) (j : Fin 2) (z : X 2) :
    partialX j (crossCoord ε e) z = R ε e.1 j := by
  unfold crossCoord
  rw [partialX_sub (along_smooth _) (contDiff_const.mul (offset_smooth _)),
    partialX_mul contDiff_const (offset_smooth _), partialX_const, offset_partial]
  unfold along
  rw [v_partial]
  fin_cases j <;> simp [R,normal] <;> ring

end Milton.P11
