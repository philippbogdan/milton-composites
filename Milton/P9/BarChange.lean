import Milton.P9.BarGeometry
import Milton.P9.Normalized
import Milton.P9.AffineStress

/-! The shear carrying the coordinate bar onto its prescribed slope.
Forces and stresses transform covariantly. The displacement transforms
by the inverse transpose. This preserves the transverse jump condition. -/

noncomputable section
namespace Milton.P9.Bar
open Milton.Elastic Milton.Bounds
open scoped Matrix

variable {d : ℕ}

def shearEntry (i : Fin d) (b : X d) : Mat d :=
  Matrix.of fun j k => if k = i then b j else (1 : Mat d) j k

variable (q : Bar d)

def forward : Mat d := shearEntry q.i q.b

def backward : Mat d := shearEntry q.i (2 • (Pi.single q.i 1 : X d) - q.b)

theorem shearEntry_apply (i : Fin d) (b z : X d) :
    shearEntry i b *ᵥ z = z + z i • (b - Pi.single i 1) := by
  have he : shearEntry i b = 1 +
      Matrix.of (fun j k => if k = i then (b - (Pi.single i 1 : X d) : X d) j else 0) := by
    ext j k
    by_cases h : k = i
    · subst k
      simp [shearEntry, Matrix.one_apply,Pi.single_apply]
    · simp [shearEntry,h]
  rw [he,Matrix.add_mulVec,Matrix.one_mulVec]
  congr 1
  funext j
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem forward_apply (z : X d) : q.forward *ᵥ z = q.shear z :=
  shearEntry_apply _ _ _

theorem backward_apply (z : X d) : q.backward *ᵥ z = q.unshear z := by
  rw [backward,shearEntry_apply,unshear]
  have he : (2 : ℕ) • (Pi.single q.i (1 : ℝ) : X d) - q.b - Pi.single q.i 1 =
      -(q.b - Pi.single q.i 1) := by rw [two_smul]; abel
  rw [he,smul_neg,← sub_eq_add_neg]

theorem forward_backward : q.forward * q.backward = 1 := by
  have h (z : X d) : (q.forward * q.backward) *ᵥ z = (1 : Mat d) *ᵥ z := by
    rw [← Matrix.mulVec_mulVec, q.backward_apply, q.forward_apply,q.shear_unshear,
      Matrix.one_mulVec]
  ext i j
  have hc := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hc
  exact congrFun hc i

def basisChange : Lattice d := physical q.forward_backward

theorem basisChange_apply (z : X d) : q.basisChange z = q.shear z := q.forward_apply z

theorem basisChange_symm (z : X d) : q.basisChange.symm z = q.unshear z := q.backward_apply z

def act : Tensor d := pullCLM q.forwardᵀ

def spin : Lattice d := physical (transpose_inverse (mul_eq_one_comm.mp q.forward_backward))

theorem spin_axis (v : X d) : q.spin v q.i = v ⬝ᵥ q.b := by
  change (∑ k, q.forward k q.i * v k) = ∑ k, v k * q.b k
  simp [forward,shearEntry,mul_comm]

theorem spin_symm (v : X d) : q.spin.symm v = mulVecCL q.backwardᵀ v := rfl

theorem act_background (p : ℝ → ℝ) (z : X d) :
    q.act (background q.i p z) = q.profile p z := by
  unfold background profile
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  rw [act,pullCLM_apply,← sym_congrGrad]
  apply congrArg sym
  funext j k
  rw [congrGrad_apply]
  simp [Pi.single_apply,forward,shearEntry]

end Milton.P9.Bar
