import Milton.P4.LowOrder
import Milton.P4.Jet

/-!
# Quadratic part of the stress determinant

The longitudinal coefficient is positive because the two tilted
heights have a strictly negative quadratic term in their product.
In each transverse direction the mixed Hessian entry lowers
the coefficient by a term proportional to c².
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Matrix

def alpha : Poly := fun δ _ => a^2 - δ^2
def w : ℝ := a*s
def Q₀ : ℝ := w^2
def Q₁ : ℝ := w^2 * (1-a^2) * c^2
def Q₂ : ℝ := w^2 * (12*a^2-w*c^2)

def quadratic : Poly :=
  fun δ z => -Q₀*δ^2 + Q₁*(z 0)^2 + Q₂*((z 1)^2+(z 2)^2)

def stressField (A : MatrixPoly) : MatrixPoly :=
  fun δ z => stress (alpha δ z) (A δ z)

def determinant (A : MatrixPoly) : Poly :=
  fun δ z => (stressField A δ z).det

theorem alpha_poly : Vanish 0 alpha :=
  (Vanish.const (a^2)).sub ((Vanish.delta.pow 2).lower (by decide))

theorem positive_weights : 0 < Q₀ ∧ 0 < Q₁ ∧ 0 < Q₂ := by
  norm_num [Q₀,Q₁,Q₂,w,s,a,c]

theorem quadratic_order : Vanish 2 quadratic :=
  (((Vanish.const (-Q₀)).mul (Vanish.delta.pow 2)).add
    ((Vanish.const Q₁).mul ((Vanish.coord 0).pow 2))).add
    ((Vanish.const Q₂).mul (((Vanish.coord 1).pow 2).add ((Vanish.coord 2).pow 2)))

private theorem stress_center :
    AgreeMat 1 (stressField base) (fun _ _ => stress (a^2) (anchor s)) := by
  intro i j
  apply (base_anchor.stress_agree alpha_poly i j).trans
  refine ⟨Vanish.const _,?_⟩
  convert (((Vanish.delta.pow 2).mul (Vanish.const ((1:Mat) i j))).neg.lower
    (show 1 ≤ 1*2+0 by decide)) using 1
  funext δ z
  simp only [alpha,stress,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

private def m₀₀ : Poly := fun δ z =>
  -δ^2 + (1-a^2)*(X δ z)^2 + 12*a^2*((z 1)^2+(z 2)^2)
private def m₀₁ : Poly := fun δ z => w * Y δ z
private def m₀₂ : Poly := fun δ z => -w * Z δ z

private theorem vm₀₀ : Vanish 2 m₀₀ :=
  ((Vanish.delta.pow 2).neg.add ((Vanish.const (1-a^2)).mul (vx.pow 2))).add
    ((Vanish.const (12*a^2)).mul (((Vanish.coord 1).pow 2).add ((Vanish.coord 2).pow 2)))
private theorem vm₀₁ : Vanish 1 m₀₁ := (Vanish.const w).mul vy
private theorem vm₀₂ : Vanish 1 m₀₂ := (Vanish.const (-w)).mul vz

private theorem stress₀₀ (δ : ℝ) (z : Vec) :
    stressField base δ z 0 0 = alpha δ z - (base δ z 1 1 - 1)*(base δ z 2 2 - 1) := by
  simp only [stressField,stress,Matrix.adjugate_fin_three,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  simp [base_zero]

private theorem stress₀₁ (δ : ℝ) (z : Vec) :
    stressField base δ z 0 1 = base δ z 0 1 * (base δ z 2 2 - 1) := by
  have he : base δ z 2 1 = 0 := (base_symm δ z).apply 1 2 |>.trans (base_zero _ _)
  simp [stressField,stress,Matrix.adjugate_fin_three, he, base_zero]

private theorem stress₀₂ (δ : ℝ) (z : Vec) :
    stressField base δ z 0 2 = base δ z 0 2 * (base δ z 1 1 - 1) := by
  simp [stressField,stress,Matrix.adjugate_fin_three,base_zero]

private theorem am₀₀ : Agree 3 (fun δ z => stressField base δ z 0 0) m₀₀ := by
  simp only [stress₀₀]
  have hm := (a₁₁'.sub (Agree.const 1 _)).mul (a₂₂'.sub (Agree.const 1 _))
  apply ((Agree.refl alpha_poly 3).sub hm).trans
  refine ⟨vm₀₀.lower (by decide),?_⟩
  have hr := ((Vanish.const s).mul vx).mul (vr₁₁.sub vr₂₂)
  convert hr.sub ((vr₁₁.mul vr₂₂).lower (by decide)) using 1
  funext δ z
  unfold alpha m₀₀ b₁₁ b₂₂ r₁₁ r₂₂ s
  ring

private theorem am₀₁ : Agree 2 (fun δ z => stressField base δ z 0 1) m₀₁ := by
  have hu : Agree 2 (fun δ z => base δ z 0 1) (fun δ z => s*Y δ z) := by
    refine ⟨((Vanish.const s).mul vy).lower (by decide),?_⟩
    convert (a₀₁.error.lower (show 2 ≤ 3 by decide)).add
      (((Vanish.const (2*s)).mul vx).mul vy) using 1
    funext δ z
    unfold b₀₁
    ring
  have hv : Agree 1 (fun δ z => base δ z 2 2 - 1) (fun _ _ => a) := by
    refine ⟨Vanish.const _,?_⟩
    convert (a₂₂.error.lower (show 1 ≤ 2 by decide)).sub
      ((Vanish.const s).mul vx) using 1
    funext δ z
    unfold b₂₂ s
    ring
  simp only [stress₀₁]
  convert hu.mul_of_order hv ((Vanish.const s).mul vy) hv.base
    (by decide) (r := 2) (by decide) (by decide) using 1
  funext δ z
  unfold m₀₁ w
  ring

private theorem am₀₂ : Agree 2 (fun δ z => stressField base δ z 0 2) m₀₂ := by
  have hu : Agree 2 (fun δ z => base δ z 0 2) (fun δ z => -s*Z δ z) := by
    refine ⟨((Vanish.const (-s)).mul vz).lower (by decide),?_⟩
    convert (a₀₂.error.lower (show 2 ≤ 3 by decide)).add
      (((Vanish.const (2*s)).mul vx).mul vz) using 1
    funext δ z
    unfold b₀₂
    ring
  have hv : Agree 1 (fun δ z => base δ z 1 1 - 1) (fun _ _ => a) := by
    refine ⟨Vanish.const _,?_⟩
    convert (a₁₁.error.lower (show 1 ≤ 2 by decide)).add
      ((Vanish.const s).mul vx) using 1
    funext δ z
    unfold b₁₁ s
    ring
  simp only [stress₀₂]
  convert hu.mul_of_order hv ((Vanish.const (-s)).mul vz) hv.base
    (by decide) (r := 2) (by decide) (by decide) using 1
  funext δ z
  unfold m₀₂ w
  ring

private theorem am₁₁ : Agree 1 (fun δ z => stressField base δ z 1 1) (fun _ _ => w) := by
  convert stress_center 1 1 using 1
  funext δ z
  simp [stress,anchor,Matrix.adjugate_fin_three,w,s]
  ring

private theorem am₂₂ : Agree 1 (fun δ z => stressField base δ z 2 2) (fun _ _ => w) := by
  convert stress_center 2 2 using 1
  funext δ z
  simp [stress,anchor,Matrix.adjugate_fin_three,w,s]
  ring

private theorem am₁₂ : Agree 1 (fun δ z => stressField base δ z 1 2) (fun _ _ => 0) := by
  convert stress_center 1 2 using 1
  funext δ z
  simp [stress,anchor,Matrix.adjugate_fin_three]

private theorem det_symm (M : Mat) (h : M.IsSymm) :
    M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 1 2) -
      M 0 1 * M 0 1 * M 2 2 - M 0 2 * M 0 2 * M 1 1 +
      M 0 1 * M 0 2 * (M 1 2 + M 1 2) := by
  rw [Matrix.det_fin_three,h.apply 0 1,h.apply 0 2,h.apply 1 2]
  ring

theorem stress_symmetric {M : Mat} (h : M.IsSymm) (α : ℝ) : (stress α M).IsSymm := by
  change (stress α M)ᵀ = stress α M
  simp [stress,Matrix.adjugate_transpose,h.eq]

theorem stress_quadratic :
    Vanish 3 (fun δ z => determinant base δ z - quadratic δ z) := by
  have hx := (am₁₁.mul am₂₂).sub (am₁₂.mul am₁₂)
  have h₀ := am₀₀.mul_of_order hx vm₀₀ hx.base (by decide) (r := 3) (by decide) (by decide)
  have hy := am₀₁.mul_of_order am₀₁ vm₀₁ vm₀₁ (by decide) (r := 3) (by decide) (by decide)
  have hz := am₀₂.mul_of_order am₀₂ vm₀₂ vm₀₂ (by decide) (r := 3) (by decide) (by decide)
  have hu := am₀₁.mul_of_order am₀₂ vm₀₁ vm₀₂ (by decide) (r := 3) (by decide) (by decide)
  have hv := am₁₂.add am₁₂
  have h₁ := hy.mul_of_order am₂₂ (vm₀₁.mul vm₀₁) am₂₂.base
    (by decide) (r := 3) (by decide) (by decide)
  have h₂ := hz.mul_of_order am₁₁ (vm₀₂.mul vm₀₂) am₁₁.base
    (by decide) (r := 3) (by decide) (by decide)
  have h₃ := hu.mul_of_order hv (vm₀₁.mul vm₀₂) hv.base
    (by decide) (r := 3) (by decide) (by decide)
  convert (((h₀.sub h₁).sub h₂).add h₃).error using 1
  funext δ z
  have hs : (stressField base δ z).IsSymm := stress_symmetric (base_symm _ _) _
  rw [determinant,det_symm _ hs]
  unfold m₀₀ m₀₁ m₀₂ quadratic Q₀ Q₁ Q₂ X Y Z
  ring

end Milton.P4.Patch.Profile
