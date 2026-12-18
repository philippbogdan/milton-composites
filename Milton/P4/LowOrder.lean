import Milton.P4.ProfileJets
import Milton.P4.Determinant

/-!
# The background determinant vanishes through degree three

The two transverse directions have opposite linear tilts. Their
contributions of degrees two and three to the first minor cancel
the prescribed longitudinal diagonal to those orders.
-/

noncomputable section
namespace Milton.P4.Patch.Profile

def base : MatrixPoly := fun _ => gradientMatrix potential

def X : Poly := fun _ z => c*z 0
def Y : Poly := fun _ z => c*z 1
def Z : Poly := fun _ z => c*z 2
def s : ℝ := 1+a

def b₀₀ : Poly := fun δ z =>
  s * (Y δ z ^ 2 + Z δ z ^ 2 + 3*X δ z*(Y δ z ^ 2 - Z δ z ^ 2))
def b₀₁ : Poly := fun δ z => s * (Y δ z + 2*X δ z*Y δ z)
def b₀₂ : Poly := fun δ z => s * (-Z δ z + 2*X δ z*Z δ z)
def b₁₁ : Poly := fun δ z => s * (1 + X δ z)
def b₂₂ : Poly := fun δ z => s * (1 - X δ z)
def r₁₁ : Poly := fun δ z => s * X δ z ^ 2 - 12*a*(z 1)^2
def r₂₂ : Poly := fun δ z => s * X δ z ^ 2 - 12*a*(z 2)^2

theorem vx : Vanish 1 X := (Vanish.const c).mul (Vanish.coord 0)
theorem vy : Vanish 1 Y := (Vanish.const c).mul (Vanish.coord 1)
theorem vz : Vanish 1 Z := (Vanish.const c).mul (Vanish.coord 2)

theorem v₀₀ : Vanish 2 b₀₀ := by
  unfold b₀₀
  apply (Vanish.const s).mul (m := 2)
  exact ((vy.pow 2).add (vz.pow 2)).add
    ((((Vanish.const 3).mul vx).mul ((vy.pow 2).sub (vz.pow 2))).lower (by decide))

theorem v₀₁ : Vanish 1 b₀₁ := by
  unfold b₀₁
  apply (Vanish.const s).mul (m := 1)
  exact vy.add ((((Vanish.const 2).mul vx).mul vy).lower (by decide))

theorem v₀₂ : Vanish 1 b₀₂ := by
  unfold b₀₂
  apply (Vanish.const s).mul (m := 1)
  exact vz.neg.add ((((Vanish.const 2).mul vx).mul vz).lower (by decide))

theorem v₁₁ : Vanish 0 b₁₁ :=
  (Vanish.const s).mul ((Vanish.const 1).add (vx.lower (by decide)))

theorem v₂₂ : Vanish 0 b₂₂ :=
  (Vanish.const s).mul ((Vanish.const 1).sub (vx.lower (by decide)))

theorem vr₁₁ : Vanish 2 r₁₁ :=
  ((Vanish.const s).mul (vx.pow 2)).sub
    ((Vanish.const (12*a)).mul ((Vanish.coord 1).pow 2))

theorem vr₂₂ : Vanish 2 r₂₂ :=
  ((Vanish.const s).mul (vx.pow 2)).sub
    ((Vanish.const (12*a)).mul ((Vanish.coord 2).pow 2))

theorem a₀₀ : Agree 4 (fun δ z => base δ z 0 0) b₀₀ := by
  refine ⟨v₀₀.lower (by decide), ?_⟩
  convert vanish00 using 1
  funext δ z
  unfold base b₀₀ X Y Z s
  ring

theorem a₀₁ : Agree 3 (fun δ z => base δ z 0 1) b₀₁ := by
  refine ⟨v₀₁.lower (by decide), ?_⟩
  convert vanish01 using 1
  funext δ z
  unfold base b₀₁ X Y s
  ring

theorem a₀₂ : Agree 3 (fun δ z => base δ z 0 2) b₀₂ := by
  refine ⟨v₀₂.lower (by decide), ?_⟩
  convert vanish02 using 1
  funext δ z
  unfold base b₀₂ X Z s
  ring

theorem a₁₁' : Agree 3 (fun δ z => base δ z 1 1) (fun δ z => b₁₁ δ z + r₁₁ δ z) := by
  refine ⟨v₁₁.add (vr₁₁.lower (by decide)), ?_⟩
  convert vanish11 using 1
  funext δ z
  unfold base b₁₁ r₁₁ X s
  ring

theorem a₂₂' : Agree 3 (fun δ z => base δ z 2 2) (fun δ z => b₂₂ δ z + r₂₂ δ z) := by
  refine ⟨v₂₂.add (vr₂₂.lower (by decide)), ?_⟩
  convert vanish22 using 1
  funext δ z
  unfold base b₂₂ r₂₂ X s
  ring

theorem a₁₁ : Agree 2 (fun δ z => base δ z 1 1) b₁₁ := by
  refine ⟨v₁₁,?_⟩
  convert (a₁₁'.error.lower (by decide : 2 ≤ 3)).add vr₁₁ using 1
  funext δ z
  ring

theorem a₂₂ : Agree 2 (fun δ z => base δ z 2 2) b₂₂ := by
  refine ⟨v₂₂,?_⟩
  convert (a₂₂'.error.lower (by decide : 2 ≤ 3)).add vr₂₂ using 1
  funext δ z
  ring

theorem base_symm (δ : ℝ) (z : Vec) : (base δ z).IsSymm :=
  Matrix.isSymm_one.add (Potential.hess_symm (potential_smooth.of_le (by simp)) _)

theorem base_zero (δ : ℝ) (z : Vec) : base δ z 1 2 = 0 := by
  rw [base,gradientMatrix,hess_potential]
  rfl

theorem base_anchor : AtAnchor base s := by
  have h₀ : Agree 1 (fun δ z => base δ z 0 0) (fun _ _ => 0) :=
    ⟨Vanish.const _,by
      simpa only [sub_zero] using (a₀₀.lower (by decide : 1 ≤ 4)).vanish
        (v₀₀.lower (by decide))⟩
  have h₁ : Agree 1 (fun δ z => base δ z 0 1) (fun _ _ => 0) :=
    ⟨Vanish.const _,by simpa only [sub_zero] using (a₀₁.lower (by decide : 1 ≤ 3)).vanish v₀₁⟩
  have h₂ : Agree 1 (fun δ z => base δ z 0 2) (fun _ _ => 0) :=
    ⟨Vanish.const _,by simpa only [sub_zero] using (a₀₂.lower (by decide : 1 ≤ 3)).vanish v₀₂⟩
  have h₃ : Agree 1 (fun δ z => base δ z 1 1) (fun _ _ => s) := by
    refine ⟨Vanish.const _,?_⟩
    convert (a₁₁.error.lower (by decide : 1 ≤ 2)).add ((Vanish.const s).mul vx) using 1
    funext δ z
    unfold b₁₁
    ring
  have h₄ : Agree 1 (fun δ z => base δ z 2 2) (fun _ _ => s) := by
    refine ⟨Vanish.const _,?_⟩
    convert (a₂₂.error.lower (by decide : 1 ≤ 2)).sub ((Vanish.const s).mul vx) using 1
    funext δ z
    unfold b₂₂
    ring
  have h₅ : Agree 1 (fun δ z => base δ z 1 2) (fun _ _ => 0) := by
    simp only [base_zero]
    exact Agree.const _ _
  have hs (i j : Fin 3) (δ : ℝ) (z : Vec) : base δ z j i = base δ z i j :=
    (base_symm _ _).apply _ _
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [anchor]
  · exact h₀
  · exact h₁
  · exact h₂
  · simpa only [hs 0 1] using h₁
  · exact h₃
  · exact h₅
  · simpa only [hs 0 2] using h₂
  · simpa only [hs 1 2] using h₅
  · exact h₄

theorem base_determinant (δ : ℝ) (z : Vec) :
    (base δ z).det =
      base δ z 0 0 * (base δ z 1 1 * base δ z 2 2) -
      base δ z 0 1 * base δ z 0 1 * base δ z 2 2 -
      base δ z 0 2 * base δ z 0 2 * base δ z 1 1 := by
  rw [base, gradientMatrix, hess_potential]
  simp [Matrix.det_fin_three]
  ring

theorem det_vanish : Vanish 4 (fun δ z => (base δ z).det) := by
  have h₀ := a₀₀.mul_of_order (a₁₁.mul a₂₂) v₀₀ (v₁₁.mul v₂₂) (by decide)
    (r := 4) (by decide) (by decide)
  have h₁ := a₀₁.mul_of_order a₀₁ v₀₁ v₀₁ (by decide) (r := 4) (by decide) (by decide)
  have h₂ := a₀₂.mul_of_order a₀₂ v₀₂ v₀₂ (by decide) (r := 4) (by decide) (by decide)
  have h₃ := h₁.mul_of_order a₂₂ (v₀₁.mul v₀₁) v₂₂ (by decide) (r := 4) (by decide) (by decide)
  have h₄ := h₂.mul_of_order a₁₁ (v₀₂.mul v₀₂) v₁₁ (by decide) (r := 4) (by decide) (by decide)
  simp only [base_determinant]
  apply ((h₀.sub h₃).sub h₄).vanish
  have hh := ((vx.pow 3).mul ((vy.pow 2).sub (vz.pow 2))).lower (by decide : 4 ≤ 1*3+(1*2))
  have hj := (vx.pow 2).mul ((vy.pow 2).add (vz.pow 2))
  convert (Vanish.const (s^3)).mul (hh.sub hj) using 1
  funext δ z
  unfold b₀₀ b₀₁ b₀₂ b₁₁ b₂₂
  ring

end Milton.P4.Patch.Profile
