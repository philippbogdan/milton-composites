import Milton.P4.Matrix
import Milton.P4.Cut

/-!
Conditional work. Only the vanishing of products of paired jumps is
needed in the estimates. The map from an actual laminate to these
identities uses the matching tangential and normal components.
-/
noncomputable section
namespace Milton.P4
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Sample

variable {α : Type} (s : Sample α)

theorem E_trace (A : α → Mat) :
    s.E (fun i => (A i).trace) = (s.E A).trace :=
  s.E_apply A Matrix.trace Matrix.trace_add Matrix.trace_smul

theorem E_transpose (A : α → Mat) :
    s.E (fun i => (A i)ᵀ) = (s.E A)ᵀ :=
  s.E_apply A Matrix.transpose Matrix.transpose_add Matrix.transpose_smul

theorem E_mulMat_right (A : α → Mat) (B : Mat) :
    s.E (fun i => A i * B) = s.E A * B :=
  s.E_apply A (fun X => X * B) (fun X Y => add_mul X Y B) (fun c X => Matrix.smul_mul c X B)

theorem E_mulMat (B : Mat) (A : α → Mat) :
    s.E (fun i => B * A i) = B * s.E A :=
  s.E_apply A (fun X => B * X) (mul_add B) (Matrix.mul_smul B)

theorem E_dot_right (A : α → Mat) (B : Mat) :
    s.E (fun i => dot (A i) B) = dot (s.E A) B :=
  s.E_apply A (fun X => dot X B) (fun X Y => add_dot X Y B) (fun c X => smul_dot X B c)

theorem E_dot (B : Mat) (A : α → Mat) :
    s.E (fun i => dot B (A i)) = dot B (s.E A) :=
  s.E_apply A (dot B) (dot_add B) (fun c X => dot_smul B X c)

theorem variance (A : α → Mat) :
    s.E (fun i => ‖A i - s.E A‖^2) = s.E (fun i => ‖A i‖^2) - ‖s.E A‖^2 := by
  simp only [mnorm_sub, E_add, E_sub, E_mul, E_dot_right, E_const, dot_self]
  ring

/-- The work of two fields has no covariance. -/
def Work (A B : α → Mat) : Prop :=
  s.E (fun i => (A i)ᵀ * B i) = (s.E A)ᵀ * s.E B

def Jump (l r : Sample α) (A B : α → Mat) : Prop :=
  (l.E A - r.E A)ᵀ * (l.E B - r.E B) = 0

variable {s} {A B C : α → Mat}

theorem Work.mix {l r : Sample α} (h : l.Work A B) (g : r.Work A B)
    (q : Jump l r A B) (θ : ℝ) : (mix θ l r).Work A B := by
  unfold Work at *
  unfold Jump at q
  rw [transpose_sub, sub_mul, mul_sub, mul_sub] at q
  simp only [E, h, g, transpose_add, transpose_smul, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul]
  have he := congrArg (fun x : Mat => (θ*(1-θ)) • x) q
  simp only [smul_zero] at he
  rw [← sub_zero (_ + _), ← he]
  module

theorem Work.dot_eq (h : s.Work A B) :
    s.E (fun i => dot (A i) (B i)) = dot (s.E A) (s.E B) := by
  unfold dot
  rw [E_trace, h]

theorem Work.const_left (s : Sample α) (D : Mat) (B : α → Mat) :
    s.Work (fun _ => D) B := by
  unfold Work
  rw [E_mulMat, E_const]

theorem Work.const_right (s : Sample α) (A : α → Mat) (D : Mat) :
    s.Work A (fun _ => D) := by
  unfold Work
  rw [E_mulMat_right, E_const, E_transpose]

theorem Work.add_left (h : s.Work A C) (g : s.Work B C) :
    s.Work (fun i => A i + B i) C := by
  unfold Work at *
  simp only [transpose_add, add_mul, E_add, h, g]

theorem Work.sub_left (h : s.Work A C) (g : s.Work B C) :
    s.Work (fun i => A i - B i) C := by
  unfold Work at *
  simp only [transpose_sub, sub_mul, E_sub, h, g]

theorem Work.smul_left (h : s.Work A C) (c : ℝ) :
    s.Work (fun i => c • A i) C := by
  unfold Work at *
  simp only [transpose_smul, Matrix.smul_mul, E_smul, h]

theorem Work.add_right (h : s.Work C A) (g : s.Work C B) :
    s.Work C (fun i => A i + B i) := by
  unfold Work at *
  simp only [mul_add, E_add, h, g]

theorem Work.sub_right (h : s.Work C A) (g : s.Work C B) :
    s.Work C (fun i => A i - B i) := by
  unfold Work at *
  simp only [mul_sub, E_sub, h, g]

theorem Work.smul_right (h : s.Work C A) (c : ℝ) :
    s.Work C (fun i => c • A i) := by
  unfold Work at *
  simp only [Matrix.mul_smul, E_smul, h]

theorem Work.symm (h : s.Work A B) : s.Work B A := by
  unfold Work at *
  have he := congrArg Matrix.transpose h
  rw [← E_transpose] at he
  simpa only [transpose_mul, transpose_transpose] using he

end Sample

/-- Data recorded at a terminal label, with minority share b at the root. -/
structure Label (b : ℝ) where
  core : Bool
  W : Mat
  D : Mat
  symm : Wᵀ = W
  tr : W.trace = (if core then 1 else 0) - (1-b)

namespace Label
variable {b : ℝ}

def χ (x : Label b) : ℝ := if x.core then 1 else 0
def Y (t : ℝ) (x : Label b) : Mat := t • (1:Mat) - b⁻¹ • x.W + x.D
def J (t : ℝ) (x : Label b) : Mat := x.χ • Y t x + b • x.D
def Z (x : Label b) : Mat := x.χ • (1:Mat) - x.W

@[simp] theorem χ_sq (x : Label b) : x.χ ^ 2 = x.χ := by
  unfold χ; split <;> norm_num

theorem χ_nonneg (x : Label b) : 0 ≤ x.χ := by unfold χ; split <;> simp
theorem χ_le (x : Label b) : x.χ ≤ 1 := by unfold χ; split <;> simp
theorem tr_eq (x : Label b) : x.W.trace = x.χ - (1-b) := x.tr

theorem E_Y (s : Sample (Label b)) (t : ℝ) :
    s.E (Y t) = t • (1:Mat) - b⁻¹ • s.E W + s.E D := by
  unfold Y
  rw [Sample.E_add, Sample.E_sub, Sample.E_smul _ b⁻¹, Sample.E_const]

theorem E_J (s : Sample (Label b)) (t : ℝ) :
    s.E (J t) = s.E (fun i => i.χ • Y t i) + b • s.E D := by
  unfold J
  rw [Sample.E_add, Sample.E_smul]

theorem E_Z (s : Sample (Label b)) :
    s.E Z = s.E χ • (1:Mat) - s.E W := by
  unfold Z
  rw [Sample.E_sub, Sample.E_smul_right]

theorem E_symm (s : Sample (Label b)) : (s.E W)ᵀ = s.E W := by
  rw [← Sample.E_transpose]
  simp only [symm]

theorem E_tr (s : Sample (Label b)) : (s.E W).trace = s.E χ - (1-b) := by
  rw [← Sample.E_trace]
  simp only [tr_eq, Sample.E_sub, Sample.E_const]

end Label
end Milton.P4
