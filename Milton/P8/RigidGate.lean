import Milton.P8.RigidTemplate

/-!
Clipped linear transmissions for edge and point hinges. A bounded
coordinate is exact on each of two parallel tubes. Each gate is either
zero or linear on the corresponding closed solid sector.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic Set
open scoped NNReal

variable {a t x y z : ℝ}

def clip (x : ℝ) := max (-1 : ℝ) (min x 1)

theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_eq (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [clip,min_eq_left hr,max_eq_right hl]

theorem clip_neg (h : x ≤ -1) : clip x = -1 := by
  rw [clip,max_eq_left ((min_le_left _ _).trans h)]

theorem clip_pos (h : 1 ≤ x) : clip x = 1 := by
  rw [clip,min_eq_right h,max_eq_right (by norm_num)]

def foldCoord (a x : ℝ) := clip x + clip (x-a) - clip (x-a/2)

theorem foldCoord_bound (a x : ℝ) : |foldCoord a x| ≤ 3 := by
  have h₀ := abs_le.mp (abs_clip_le x)
  have h₁ := abs_le.mp (abs_clip_le (x-a))
  have h₂ := abs_le.mp (abs_clip_le (x-a/2))
  unfold foldCoord
  rw [abs_le]
  constructor <;> linarith

theorem foldCoord_zero (ha : a = 0 ∨ 4 ≤ |a|) (hx : |x| ≤ 1) :
    foldCoord a x = x := by
  unfold foldCoord
  rw [clip_eq hx]
  rcases ha with rfl | ha
  · simp
  · rw [le_abs] at ha
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    rcases ha with ha | ha
    · rw [clip_neg (show x-a ≤ -1 by linarith),clip_neg (show x-a/2 ≤ -1 by linarith)]
      ring
    · rw [clip_pos (show 1 ≤ x-a by linarith),clip_pos (show 1 ≤ x-a/2 by linarith)]
      ring

theorem foldCoord_other (ha : a = 0 ∨ 4 ≤ |a|) (hx : |x-a| ≤ 1) :
    foldCoord a x = x-a := by
  unfold foldCoord
  rw [clip_eq hx]
  rcases ha with rfl | ha
  · simp
  · rw [le_abs] at ha
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    rcases ha with ha | ha
    · rw [clip_pos (show 1 ≤ x by linarith),clip_pos (show 1 ≤ x-a/2 by linarith)]
      ring
    · rw [clip_neg (show x ≤ -1 by linarith),clip_neg (show x-a/2 ≤ -1 by linarith)]
      ring

def gate (t y z : ℝ) :=
  max (-(2 * max 0 (t+y))) (min z (2 * max 0 (t+y)))

def On (t y : ℝ) : Prop := |t| ≤ 2*(t+y) ∧ |y| ≤ 2*(t+y)
def Off (t y : ℝ) : Prop := t+y ≤ 0

theorem gate_off (h : Off t y) (z : ℝ) : gate t y z = 0 := by
  rw [gate,max_eq_left h,mul_zero,neg_zero,max_eq_left (min_le_right _ _)]

theorem gate_on (h : |z| ≤ 2*(t+y)) : gate t y z = z := by
  have h' := h.trans (mul_le_mul_of_nonneg_left (le_max_right 0 (t+y)) (by norm_num))
  obtain ⟨hl,hr⟩ := abs_le.mp h'
  rw [gate,min_eq_left hr,max_eq_right hl]

theorem On.far (ht : 6 ≤ t) (hy : |y| ≤ 3) : On t y := by
  have h := abs_le.mp hy
  unfold On
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem Off.far (ht : t ≤ -3) (hy : |y| ≤ 3) : Off t y := by
  have h := abs_le.mp hy
  unfold Off
  linarith

theorem gate_transfer (ht : 24 ≤ t) (hy : |y| ≤ 3) :
    gate (t-(-16)) y (t-(-16)) - gate (t-16) y (t-16) = 32 ∧
      gate (t-(-16)) y y - gate (t-16) y y = 0 := by
  have hl := On.far (show 6 ≤ t-(-16) by linarith) hy
  have hr := On.far (show 6 ≤ t-16 by linarith) hy
  rw [gate_on hl.1,gate_on hl.2,gate_on hr.1,gate_on hr.2,sub_self]
  exact ⟨by ring,rfl⟩

section
variable {E D F : Type*} [PseudoMetricSpace D] [NormedAddCommGroup E]
  [NormedAddCommGroup F]

theorem IsLip.const (x : E) : IsLip (fun _ : D => x) :=
  ⟨0,LipschitzWith.of_dist_le_mul (by simp)⟩

theorem IsLip.id : IsLip (fun x : E => x) :=
  ⟨1,LipschitzWith.of_dist_le_mul (by simp)⟩

theorem IsLip.comp {f : E → F} {g : D → E} (hf : IsLip f) (hg : IsLip g) :
    IsLip (fun x => f (g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,ha.comp hb⟩

theorem IsLip.add {f g : D → E} (hf : IsLip f) (hg : IsLip g) :
    IsLip (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,ha.add hb⟩

theorem IsLip.sub {f g : D → E} (hf : IsLip f) (hg : IsLip g) :
    IsLip (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,ha.sub hb⟩

theorem IsLip.neg {f : D → E} (hf : IsLip f) :
    IsLip (fun x => -f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨_,ha.neg⟩

theorem IsLip.max {f g : D → ℝ} (hf : IsLip f) (hg : IsLip g) :
    IsLip (fun x => max (f x) (g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,ha.max hb⟩

theorem IsLip.min {f g : D → ℝ} (hf : IsLip f) (hg : IsLip g) :
    IsLip (fun x => min (f x) (g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,ha.min hb⟩

theorem IsLip.clm [NormedSpace ℝ E] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    IsLip A := ⟨_,A.lipschitzWith⟩

theorem IsLip.smul [NormedSpace ℝ E] {f : D → E} (hf : IsLip f) (a : ℝ) :
    IsLip (fun x => a • f x) :=
  (IsLip.clm (a • ContinuousLinearMap.id ℝ E)).comp hf

theorem IsLip.smul_const [NormedSpace ℝ E] {f : D → ℝ} (hf : IsLip f) (a : E) :
    IsLip (fun x => f x • a) :=
  (IsLip.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight a)).comp hf

theorem IsLip.mul {f : D → ℝ} (hf : IsLip f) (a : ℝ) :
    IsLip (fun x => a * f x) := hf.smul a

theorem IsLip.div_const {f : D → ℝ} (hf : IsLip f) (a : ℝ) :
    IsLip (fun x => f x / a) := by
  simpa only [div_eq_inv_mul] using hf.mul a⁻¹

theorem IsLip.sum {ι : Type*} (s : Finset ι) {f : ι → D → E} (hf : ∀ i ∈ s, IsLip (f i)) :
    IsLip (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (IsLip.const (D := D) (0:E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem IsLip.clip {f : D → ℝ} (hf : IsLip f) : IsLip (fun x => clip (f x)) :=
  (IsLip.const (-1)).max (hf.min (IsLip.const 1))

theorem IsLip.foldCoord {f : D → ℝ} (hf : IsLip f) (a : ℝ) :
    IsLip (fun x => foldCoord a (f x)) :=
  (hf.clip.add (hf.sub (IsLip.const a)).clip).sub (hf.sub (IsLip.const (a/2))).clip

theorem IsLip.gate {f g h : D → ℝ} (hf : IsLip f) (hg : IsLip g) (hh : IsLip h) :
    IsLip (fun x => gate (f x) (g x) (h x)) := by
  have hp := ((IsLip.const 0).max (hf.add hg)).mul 2
  exact hp.neg.max (hh.min hp)
end

end Milton.P8.Rigid
