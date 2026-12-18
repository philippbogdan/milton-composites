import Milton.P11.Coordinates
import Mathlib.Tactic.IntervalCases

/-! Elementary metric and incidence facts for the six faces. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Set

def nextFace (e : Face) : Face := (e.1 + 1, e.2)
def flipFace (e : Face) : Face := (e.1, !e.2)
def across (e : Face) : X 2 := (2*dir e.2) • normal e.1

theorem u_cycle (i : Axis) (z : X 2) : u (i+1) (turn z) = u i z := by
  fin_cases i <;> norm_num [u,ca,da,turn_apply,horiz,vert] <;>
    ring_nf <;> rw [sqrt3_sq] <;> ring

theorem v_cycle (i : Axis) (z : X 2) : v (i+1) (turn z) = v i z := by
  fin_cases i <;> norm_num [v,ca,da,turn_apply,horiz,vert] <;>
    ring_nf <;> rw [sqrt3_sq] <;> ring

@[simp] theorem distFace_cycle (e : Face) (z : X 2) :
    distFace (nextFace e) (turn z) = distFace e z := by
  simp [distFace,nextFace,u_cycle]

@[simp] theorem offset_cycle (e : Face) (z : X 2) :
    offset (nextFace e) (turn z) = offset e z := by
  simp [offset,nextFace,u_cycle]

@[simp] theorem along_cycle (e : Face) (z : X 2) :
    along (nextFace e) (turn z) = along e z := by
  simp [along,nextFace,v_cycle]

@[simp] theorem cross_cycle (e : Face) (z : X 2) (ε : ℝ) :
    crossCoord ε (nextFace e) (turn z) = crossCoord ε e z := by
  simp only [crossCoord,offset_cycle,along_cycle]

theorem nextFace_surj (f : Face) : ∃ e, nextFace e = f := by
  refine ⟨(f.1-1, f.2),?_⟩
  simp [nextFace]

theorem offset_across (e : Face) (z : X 2) :
    offset (flipFace e) (z - across e) = offset e z := by
  simp [offset,flipFace,across,normal,u,horiz,vert]
  ring_nf
  rw [sqrt3_sq]
  linear_combination (-2 * dir e.2) * unit_axis e.1

theorem along_across (e : Face) (z : X 2) :
    along (flipFace e) (z - across e) = along e z := by
  simp [along,flipFace,across,normal,v,horiz,vert]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem distFace_eq (e : Face) (z : X 2) : distFace e z = dir e.2 * offset e z := by
  unfold distFace offset
  rw [mul_sub, ← sq, dir_sq]

theorem distFace_across (e : Face) (z : X 2) :
    distFace (flipFace e) (z - across e) = - distFace e z := by
  rw [distFace_eq, distFace_eq, offset_across]
  simp [flipFace]

theorem hex_iff {z : X 2} : z ∈ hex ↔ ∀ i, |u i z| ≤ 1 := by
  change |horiz z| ≤ 1 ∧ |horiz z| + |vert z| ≤ 2 ↔ _
  have h0 : u 0 z = horiz z := by norm_num [u,ca,da]
  have h1 : u 1 z = (-horiz z + vert z)/2 := by norm_num [u,ca,da]; ring
  have h2 : u 2 z = (-horiz z - vert z)/2 := by norm_num [u,ca,da]; ring
  constructor
  · intro h i
    fin_cases i
    · exact h0.symm ▸ h.1
    · change |u 1 z| ≤ _
      rw [h1,abs_le]
      constructor <;> linarith [h.2, le_abs_self (horiz z), neg_le_abs (horiz z),
        le_abs_self (vert z), neg_le_abs (vert z)]
    · change |u 2 z| ≤ _
      rw [h2,abs_le]
      constructor <;> linarith [h.2, le_abs_self (horiz z), neg_le_abs (horiz z),
        le_abs_self (vert z), neg_le_abs (vert z)]
  · intro h
    have h3 := h 1
    have h4 := h 2
    rw [h1, abs_le] at h3
    rw [h2, abs_le] at h4
    refine ⟨h0 ▸ h 0,?_⟩
    rcases le_total 0 (horiz z) with hx|hx <;> rcases le_total 0 (vert z) with hy|hy <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hx,hy] <;> linarith

theorem hex_turn {z : X 2} (h : z ∈ hex) : turn z ∈ hex := by
  refine hex_iff.mpr fun i => ?_
  have h' := hex_iff.mp h (i-1)
  simpa using (show |u (i-1+1) (turn z)| ≤ 1 by rw [u_cycle]; exact h')

theorem hex_uv {z : X 2} (h : z ∈ hex) (i : Axis) :
    |u i z| + |v i z| ≤ 2 := by
  have h₀ {x : X 2} (hx : x ∈ hex) : |u 0 x| + |v 0 x| ≤ 2 := by
    simpa [u,v,ca,da,horiz,vert] using hx.2
  fin_cases i
  · exact h₀ h
  · have ht : |u (1+1+1) (turn (turn z))| + |v (1+1+1) (turn (turn z))| ≤ 2 :=
      h₀ (hex_turn (hex_turn h))
    rw [u_cycle, u_cycle, v_cycle, v_cycle] at ht
    exact ht
  · have ht : |u (2+1) (turn z)| + |v (2+1) (turn z)| ≤ 2 := h₀ (hex_turn h)
    rw [u_cycle, v_cycle] at ht
    exact ht

theorem distFace_nonpos {z : X 2} (h : z ∈ hex) (e : Face) : distFace e z ≤ 0 := by
  unfold distFace
  apply sub_nonpos.mpr
  exact (le_abs_self _).trans (by rw [abs_mul, abs_dir, one_mul]; exact hex_iff.mp h e.1)

theorem abs_offset {z : X 2} (h : z ∈ hex) (e : Face) :
    |offset e z| = - distFace e z := by
  have he := congrArg (fun x : ℝ => |x|) (distFace_eq e z)
  simpa only [abs_of_nonpos (distFace_nonpos h e), abs_mul, abs_dir, one_mul] using he.symm

theorem abs_along {z : X 2} (h : z ∈ hex) (e : Face) :
    |along e z| ≤ 1 - distFace e z := by
  have he : dir e.2 * u e.1 z ≤ |u e.1 z| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_dir, one_mul])
  unfold along distFace
  linarith [hex_uv h e.1]

/-- The tangential sign of the vertex shared with axis j. -/
def cornerSign (e : Face) (j : Axis) : ℝ :=
  if j = e.1 + 1 then -dir e.2 else dir e.2

theorem corner_sign (e : Face) (j : Axis) : cornerSign e j = 1 ∨ cornerSign e j = -1 := by
  unfold cornerSign
  split <;> rcases dir_cases e.2 with h|h <;> simp [h]

theorem axes_sum (i j : Axis) (h : i ≠ j) (z : X 2) :
    ∃ k, u i z + u j z = - u k z := by
  refine ⟨3-i-j,?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (norm_num [u,ca,da]; ring)

theorem axes_along (i j : Axis) (h : i ≠ j) (z : X 2) :
    v i z = if j = i+1 then u i z + 2*u j z else -(u i z + 2*u j z) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (norm_num [u,v,ca,da]; ring)

theorem near_incidence {z : X 2} (hz : z ∈ hex) (e f : Face) (hne : e ≠ f)
    (he : -(1/3) ≤ distFace e z) (hf : -(1/3) ≤ distFace f z) :
    e.1 ≠ f.1 ∧ dir f.2 = -dir e.2 := by
  unfold distFace at he hf
  have h : e.1 ≠ f.1 := by
    intro hq
    have h₁ : e.2 ≠ f.2 := fun ha => hne (Prod.ext hq ha)
    have hd : dir f.2 = -dir e.2 := by
      cases hx : e.2 <;> cases hy : f.2 <;> simp [hx,hy,dir] at h₁ ⊢
    rw [← hq,hd] at hf
    linarith
  refine ⟨h,?_⟩
  obtain ⟨i,hi⟩ := axes_sum e.1 f.1 h z
  have ha := abs_le.mp (hex_iff.mp hz i)
  rcases dir_cases e.2 with h₁|h₁ <;> rcases dir_cases f.2 with h₂|h₂ <;>
    simp [h₁,h₂] at he hf ⊢ <;> linarith

theorem along_vertex {z : X 2} (e f : Face)
    (hi : e.1 ≠ f.1) (hd : dir f.2 = -dir e.2) :
    |along e z - cornerSign e f.1| = |offset e z + 2*offset f z| := by
  unfold along cornerSign offset
  rw [axes_along e.1 f.1 hi, hd]
  split
  · congr 1
    ring
  · rw [← abs_neg (-(u e.1 z + 2*u f.1 z) - dir e.2)]
    congr 1
    ring

end Milton.P11
