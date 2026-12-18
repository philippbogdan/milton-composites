import Milton.P11.RodData
import Milton.P11.Extend

/-! Separation of the moving parts of a face from corners. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Set Filter
open scoped Topology ContDiff

def Near (w b : ℝ) (e : Face) (z : X 2) := -w*b ≤ distFace e z

variable {w w' b C : ℝ} {z : X 2} {e f : Face}

theorem Near.mono (h : Near w b e z) (hb : Small b) (hw : w ≤ w') : Near w' b e z :=
  (mul_le_mul_of_nonneg_right (neg_le_neg hw) hb.pos.le).trans h

theorem Near.offset (h : Near w b e z) (hz : z ∈ hex) :
    |P11.offset e z| ≤ w*b := by
  rw [abs_offset hz]
  unfold Near at h
  linarith

theorem Near.along (h : Near w b e z) (hz : z ∈ hex) :
    |P11.along e z| ≤ 1 + w*b := by
  have hh := abs_along hz e
  unfold Near at h
  linarith

theorem cross_est (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z) :
    |crossCoord (b^2) e z - along e z| ≤ 3*b^2 := by
  have h : |offset e z| ≤ 1 := (he.offset hz).trans (by linarith [hb.le])
  unfold crossCoord
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h

theorem cross_range (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z) :
    |crossCoord (b^2) e z| ≤ 1+40*b := by
  have h := abs_sub_abs_le_abs_sub (crossCoord (b^2) e z) (along e z)
  linarith [he.along hz,cross_est hb hz he,hb.sq,hb.pos]

theorem cross_interior (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z)
    (hr : crossCoord (b^2) e z ∈ Ioo (-1+100*b) (1-100*b)) :
    |along e z| < 1-90*b := by
  have h := abs_le.mp (cross_est hb hz he)
  rw [abs_lt]
  constructor <;> linarith [hr.1,hr.2,hb.sq,hb.pos]

theorem corner_faces (hb : Small b) (hz : z ∈ hex) (h : e ≠ f)
    (he : Near 9 b e z) (hf : Near 9 b f z) :
    e.1 ≠ f.1 ∧ dir f.2 = -dir e.2 := by
  apply near_incidence hz e f h <;> unfold Near at he hf <;> linarith [hb.le]

theorem corner_close (hb : Small b) (hz : z ∈ hex) (h : e ≠ f)
    (he : Near 9 b e z) (hf : Near 9 b f z) :
    |along e z - cornerSign e f.1| ≤ 27*b := by
  obtain ⟨hi,hd⟩ := corner_faces hb hz h he hf
  rw [along_vertex e f hi hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [he.offset hz, hf.offset hz]

theorem corner_outside (hb : Small b) (hz : z ∈ hex) (h : e ≠ f)
    (he : Near 9 b e z) (hf : Near 9 b f z) :
    1-50*b < |along e z| := by
  have ht := abs_le.mp (corner_close hb hz h he hf)
  rcases corner_sign e f.1 with h'|h'
  · linarith [hb.pos, le_abs_self (along e z)]
  · linarith [hb.pos, neg_le_abs (along e z)]

theorem corner_cross (hb : Small b) (hz : z ∈ hex) (h : e ≠ f)
    (he : Near 9 b e z) (hf : Near 9 b f z) :
    |crossCoord (b^2) e z - cornerSign e f.1| < 100*b := by
  exact (abs_sub_le _ (along e z) _).trans_lt
    (by linarith [corner_close hb hz h he hf, cross_est hb hz he, hb.sq, hb.pos])

theorem unique_face (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z)
    (ht : |along e z| < 1-90*b) (hf : Near 9 b f z) : e = f := by
  by_contra h
  linarith [corner_outside hb hz h he hf,hb.pos]

theorem axis_plateau (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z)
    (hs : distFace e z ≤ -3*b) :
    (dir e.2 = 1 ∧ axisCoord (b^2) e z < -b) ∨
    (dir e.2 = -1 ∧ b < axisCoord (b^2) e z) := by
  have ht : |along e z| ≤ 2 := (he.along hz).trans (by linarith [hb.le])
  have hu : |b^2 * along e z| ≤ 2*b^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b), mul_comm]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  rw [distFace_eq] at hs
  unfold axisCoord
  rcases dir_cases e.2 with h|h
  · exact Or.inl ⟨h,by rw [h] at hs; linarith [abs_le.mp hu,hb.pos,hb.sq']⟩
  · exact Or.inr ⟨h,by rw [h] at hs; linarith [abs_le.mp hu,hb.pos,hb.sq']⟩

/-- A local condition that ensures all the bending trials are inexpensive
at this point, including after rotations. -/
def Safe (b : ℝ) (S : Set ℝ) (x : X 2) : Prop :=
  ∀ e, Near 4 b e x →
    |along e x| < 1-90*b ∧ crossCoord (b^2) e x ∈ S

theorem Safe.cycle {S : Set ℝ} (h : Safe b S z) : Safe b S (turn z) := by
  intro f
  obtain ⟨e,rfl⟩ := nextFace_surj f
  simpa only [Near, distFace_cycle, along_cycle, cross_cycle] using h e

end Milton.P11
