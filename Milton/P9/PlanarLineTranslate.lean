import Milton.P9.PlanarLineLayout
import Milton.P9.PlanarTranslate

/-!
# Translations when the retained stress spans a line

For each face form the work of its stress column against the matching
strain column. The two works sum to zero. The choice of translation
solves the lower and upper bar equations separately on each face.
At the corner the sum of the two works cancels the remaining mismatch.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set
open scoped InnerProductSpace
variable {g : Size} {S E : V 2} {B : ℝ}

def work (S E : V 2) (i : I) :=
  p S i * E.val (i,i) + t S * E.val (perp i,i)

theorem balance (hE : E ∈ (Submodule.span ℝ {S})ᗮ) :
    work S E 0 + work S E 1 = 0 := by
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hE
  rw [Submodule.coe_inner,PiLp.inner_apply,Fintype.sum_prod_type] at hi
  simp [Fin.sum_univ_two,S.property 1 0] at hi
  simp only [work,p,t,perp_zero,perp_one]
  linarith

def travel (g : Size) (S E : V 2) (i : I) :=
  g.M * work S E i / (η g S * (p S i + t S))

def collarMotion (g : Size) (S E : V 2) (i : I) :=
  xy i (travel g S E i * (t S + η g S)) (travel g S E i * (η g S - p S i))

theorem linear_period (g : Size) (E : V 2) (i : I) :
    linearPart E (g.period i) = xy i (g.M * E.val (i,i)) (g.M * E.val (perp i,i)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [linearPart,Size.period,xy,mul_comm]

theorem lower_work (hA : Allowed g S B) (E : V 2) (i : I) :
    collarMotion g S E i ⬝ᵥ ray i (slope g S i false) =
      (0 : Pt) ⬝ᵥ ray i (slope g S i false) := by
  rw [collarMotion,Diag.xy_work,zero_dotProduct]
  have hh := (hA.pivot i).2.2
  simp [slope]
  field_simp
  ring

theorem upper_work (hA : Allowed g S B) (E : V 2) (i : I) :
    linearPart E (g.period i) ⬝ᵥ ray i (slope g S i true) =
      collarMotion g S E i ⬝ᵥ ray i (slope g S i true) := by
  rw [linear_period,collarMotion,Diag.xy_work,Diag.xy_work]
  have hη := hA.pos
  obtain ⟨hp,ht,_⟩ := hA.pivot i
  simp [slope,travel,work]
  field_simp
  ring

theorem arm_work (hA : Allowed g S B) (E : V 2) (i : I) :
    collarMotion g S E i ⬝ᵥ ray i (-1) = g.M * work S E i / η g S := by
  rw [collarMotion,Diag.xy_work]
  have hη := hA.pos
  have ht := (hA.pivot i).2.1
  unfold travel
  field_simp
  ring

theorem corner_work (hA : Allowed g S B) (hE : E ∈ (Submodule.span ℝ {S})ᗮ) :
    collarMotion g S E 0 ⬝ᵥ ray 0 (-1) = collarMotion g S E 1 ⬝ᵥ ray 0 (-1) := by
  have hz : work S E 1 = -work S E 0 := by linarith [balance hE]
  have hr : ray 1 (-1) = -ray 0 (-1) := by
    funext j
    fin_cases j <;> norm_num [ray,xy]
  have h₁ := arm_work hA E 1
  rw [hr,dotProduct_neg,hz,mul_neg,neg_div,neg_inj] at h₁
  exact (arm_work hA E 0).trans h₁.symm

end Milton.P9.Planar.Single
