import Milton.P4.ComplexMatrix
import Milton.P4.Field

/-!
Complex linear combinations of the real fields obey the same
conditional work identities, with adjoints in the first argument.
-/
noncomputable section
namespace Milton.P4.Sample
open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {α : Type} (s : Sample α)

theorem E_cpx (A : α → Mat) : s.E (fun i => cpx (A i)) = cpx (s.E A) :=
  s.E_apply A cpx (map_add _) cpx_smul_real

theorem E_re (A : α → ℂ) : s.E (fun i => (A i).re) = (s.E A).re :=
  s.E_apply A Complex.re Complex.add_re (by intros; simp)

theorem E_zsmul (z : ℂ) (A : α → CMat) :
    s.E (fun i => z • A i) = z • s.E A :=
  s.E_apply A (fun B => z • B) (smul_add z) (fun r B => smul_comm z r B)

theorem E_zsmul_r (A : α → ℂ) (B : CMat) :
    s.E (fun i => A i • B) = s.E A • B :=
  s.E_apply A (fun z => z • B) (fun z t => add_smul z t B)
    (fun r z => smul_assoc r z B)

theorem E_cmul (z : ℂ) (A : α → ℂ) :
    s.E (fun i => z * A i) = z * s.E A :=
  s.E_apply A (fun w => z*w) (mul_add z) (fun r w => smul_comm z r w)

theorem E_cmulMat (B : CMat) (A : α → CMat) :
    s.E (fun i => B * A i) = B * s.E A :=
  s.E_apply A (fun X => B * X) (mul_add B) (Matrix.mul_smul B)

theorem E_cmulMat_r (A : α → CMat) (B : CMat) :
    s.E (fun i => A i * B) = s.E A * B :=
  s.E_apply A (fun X => X * B) (fun X Y => add_mul X Y B) (fun c X => Matrix.smul_mul c X B)

theorem E_ctrace (A : α → CMat) :
    s.E (fun i => (A i).trace) = (s.E A).trace :=
  s.E_apply A Matrix.trace Matrix.trace_add Matrix.trace_smul

theorem E_conjTranspose (A : α → CMat) :
    s.E (fun i => (A i)ᴴ) = (s.E A)ᴴ :=
  s.E_apply A Matrix.conjTranspose Matrix.conjTranspose_add
    (fun r X => by rw [conjTranspose_smul, star_trivial])

theorem E_ip (A : CMat) (B : α → CMat) :
    s.E (fun i => ip A (B i)) = ip A (s.E B) :=
  s.E_apply B (ip A) (ip_add A) (fun r B => ip_smul_real A B r)

theorem E_ip_r (A : α → CMat) (B : CMat) :
    s.E (fun i => ip (A i) B) = ip (s.E A) B :=
  s.E_apply A (fun X => ip X B) (fun X Y => add_ip X Y B) (fun r X => smul_ip_real X B r)

theorem E_rsmul_complex (p : α → ℝ) (w : CMat) :
    s.E (fun i => (p i : ℂ) • w) = s.E p • w := by
  simp only [Complex.coe_smul, E_smul_right]

def WorkC (A B : α → CMat) : Prop :=
  s.E (fun i => (A i)ᴴ * B i) = (s.E A)ᴴ * s.E B

variable {s} {A B C : α → CMat}

theorem Work.complexify {X Y : α → Mat} (h : s.Work X Y) :
    s.WorkC (fun i => Milton.P4.cpx (X i)) (fun i => Milton.P4.cpx (Y i)) := by
  unfold WorkC
  unfold Work at h
  simp only [cpx_adj, E_cpx, ← map_mul, h]

theorem WorkC.const_left (s : Sample α) (D : CMat) (B : α → CMat) :
    s.WorkC (fun _ => D) B := by
  unfold WorkC
  rw [E_cmulMat, E_const]

theorem WorkC.const_right (s : Sample α) (A : α → CMat) (D : CMat) :
    s.WorkC A (fun _ => D) := by
  unfold WorkC
  rw [E_cmulMat_r, E_const, E_conjTranspose]

theorem WorkC.add_left (h : s.WorkC A C) (g : s.WorkC B C) :
    s.WorkC (fun i => A i + B i) C := by
  unfold WorkC at *
  simp only [conjTranspose_add, add_mul, E_add, h, g]

theorem WorkC.sub_left (h : s.WorkC A C) (g : s.WorkC B C) :
    s.WorkC (fun i => A i - B i) C := by
  unfold WorkC at *
  simp only [conjTranspose_sub, sub_mul, E_sub, h, g]

theorem WorkC.smul_left (h : s.WorkC A C) (c : ℂ) :
    s.WorkC (fun i => c • A i) C := by
  unfold WorkC at *
  simp only [conjTranspose_smul, Matrix.smul_mul, E_zsmul, h]

theorem WorkC.add_right (h : s.WorkC C A) (g : s.WorkC C B) :
    s.WorkC C (fun i => A i + B i) := by
  unfold WorkC at *
  simp only [mul_add, E_add, h, g]

theorem WorkC.sub_right (h : s.WorkC C A) (g : s.WorkC C B) :
    s.WorkC C (fun i => A i - B i) := by
  unfold WorkC at *
  simp only [mul_sub, E_sub, h, g]

theorem WorkC.smul_right (h : s.WorkC C A) (c : ℂ) :
    s.WorkC C (fun i => c • A i) := by
  unfold WorkC at *
  simp only [Matrix.mul_smul, E_zsmul, h]

theorem WorkC.probe (h : s.WorkC A B) (w : CMat) :
    s.E (fun i => ip (A i * w) (B i * w)) = ip (s.E A * w) (s.E B * w) := by
  have h₁ (X Y : CMat) : ip (X*w) (Y*w) = (wᴴ * (Xᴴ*Y) * w).trace := by
    simp only [ip, conjTranspose_mul, Matrix.mul_assoc]
  unfold WorkC at h
  simp only [h₁, E_ctrace, E_cmulMat_r, E_cmulMat, h]

theorem Work.probe {X Y : α → Mat} (h : s.Work X Y) (w : CMat) :
    s.E (fun i => ip (cpx (X i)*w) (cpx (Y i)*w)) = ip (cpx (s.E X)*w) (cpx (s.E Y)*w) := by
  simpa only [E_cpx] using h.complexify.probe w

end Milton.P4.Sample
