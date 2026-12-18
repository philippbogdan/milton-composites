import Milton.P8.Convergence

/-!
Exactly one scalar reading per independent entry, and one for volume.
For an orthonormal family b the loads bᵢ+bⱼ with i≤j determine the
restricted quadratic form. The dual perturbations below change just one
of these measurements to first order.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace

variable {d n : ℕ}

namespace Tune

abbrev Gauge (n : ℕ) := Option {a : Fin n × Fin n // a.1 ≤ a.2}

def volumeWeight : Gauge n → ℝ
  | none => 1
  | some _ => 0

def load (b : Fin n → V d) : Gauge n → V d
  | none => 0
  | some a => b a.val.1 + b a.val.2

private def cross (x y : V d) : Tensor d :=
  (1/2 : ℝ) • (InnerProductSpace.rankOne ℝ x y + InnerProductSpace.rankOne ℝ y x)

private theorem adj_cross (x y : V d) : selfAdj (cross x y) := by
  apply selfAdj_smul
  intro v w
  simp only [add_apply, inner_add_left, inner_add_right, rankOne_apply, v_inner_smul_left,
    v_inner_smul_right]
  rw [real_inner_comm x v,real_inner_comm y v,real_inner_comm w x,real_inner_comm w y]
  ring

private theorem quad_cross (x y z : V d) : quad (cross x y) z = ⟪x,z⟫_ℝ * ⟪y,z⟫_ℝ := by
  rw [cross, quad_smul, quad_add, quad, quad, rankOne_apply, rankOne_apply,
    v_inner_smul_right, v_inner_smul_right, real_inner_comm x z, real_inner_comm y z]
  ring

def perturb (b : Fin n → V d) : Gauge n → Tensor d
  | none => 0
  | some a =>
    let i := a.val.1
    let j := a.val.2
    if i = j then
      (1/2 : ℝ) • cross (b i) (b i) - (1/4 : ℝ) • cross (b i) (∑ k, b k)
    else cross (b i) (b j)

theorem adj_perturb (b : Fin n → V d) (i : Gauge n) : selfAdj (perturb b i) := by
  cases i with
  | none => exact selfAdj_zero
  | some a =>
    simp only [perturb]
    split
    · exact selfAdj_sub (selfAdj_smul _ (adj_cross _ _)) (selfAdj_smul _ (adj_cross _ _))
    · exact adj_cross _ _

private theorem inner_sum_basis {b : Fin n → V d} (hb : Orthonormal ℝ b) (i : Fin n) :
    ⟪∑ k, b k, b i⟫_ℝ = 1 := by
  rw [sum_inner]
  simp [(orthonormal_iff_ite.mp hb)]

private theorem diagonal_coeff {b : Fin n → V d} (hb : Orthonormal ℝ b)
    (i k l : Fin n) :
    quad ((1/2 : ℝ) • cross (b i) (b i) - (1/4 : ℝ) • cross (b i) (∑ j, b j))
      (b k + b l) = if k = i ∧ l = i then 1 else 0 := by
  rw [quad_sub, quad_smul, quad_smul, quad_cross, quad_cross, inner_add_right, inner_add_right,
    inner_sum_basis hb, inner_sum_basis hb, (orthonormal_iff_ite.mp hb),
    (orthonormal_iff_ite.mp hb)]
  split_ifs <;> norm_num <;> omega

private theorem cross_coeff {b : Fin n → V d} (hb : Orthonormal ℝ b)
    {i j k l : Fin n} (hij : i < j) (hkl : k ≤ l) :
    quad (cross (b i) (b j)) (b k + b l) = if k = i ∧ l = j then 1 else 0 := by
  rw [quad_cross, inner_add_right, inner_add_right]
  simp only [orthonormal_iff_ite.mp hb]
  split_ifs <;> norm_num <;> omega

theorem perturb_read {b : Fin n → V d} (hb : Orthonormal ℝ b) (i j : Gauge n) :
    volumeWeight i * volumeWeight j + quad (perturb b j) (load b i) = if i = j then 1 else 0 := by
  rcases i with _ | ⟨⟨k,l⟩,hkl⟩
  · cases j <;> simp [volumeWeight,load,quad_at_zero]
  rcases j with _ | ⟨⟨a,u⟩,hau⟩
  · simp [volumeWeight,perturb,quad_zero]
  simp only [volumeWeight,load,zero_mul,zero_add,perturb,Option.some.injEq,
    Subtype.mk.injEq,Prod.mk.injEq]
  change a ≤ u at hau
  split
  · subst u
    exact diagonal_coeff hb _ _ _
  · exact cross_coeff hb (lt_of_le_of_ne hau (by assumption)) hkl

def measureAt (b : Fin n → V d) (f : ℝ) (A : Tensor d) (i : Gauge n) : ℝ :=
  volumeWeight i * f + quad A (load b i)

theorem agree_on_family {b : Fin n → V d} {f g : ℝ} {A B : Tensor d}
    (ha : selfAdj A) (hb : selfAdj B)
    (h : ∀ i : Gauge n, measureAt b f A i = measureAt b g B i) :
    f = g ∧ ∀ i j, ⟪b i,A (b j)⟫_ℝ = ⟪b i,B (b j)⟫_ℝ := by
  have he (i j : Fin n) (hij : i ≤ j) :
      quad A (b i + b j) = quad B (b i + b j) := by
    simpa [measureAt,volumeWeight,load] using h (some ⟨(i,j),hij⟩)
  have hd (i : Fin n) : quad A (b i) = quad B (b i) := by
    have hx := he i i le_rfl
    rw [quad_add_vec ha, quad_add_vec hb, ← quad, ← quad] at hx
    linarith
  refine ⟨by simpa [measureAt,volumeWeight,load,quad_at_zero] using h none, ?_⟩
  intro i j
  rw [polarize ha, polarize hb, hd, hd]
  rcases le_total i j with hij | hji
  · rw [he i j hij]
  · rw [add_comm (b i) (b j),he j i hji]

theorem agree {f g : ℝ} {A B : Tensor d} (b : OrthonormalBasis (Fin n) ℝ (V d))
    (ha : selfAdj A) (hb : selfAdj B)
    (h : ∀ i : Gauge n, measureAt b f A i = measureAt b g B i) :
    f = g ∧ A = B := by
  obtain ⟨hf,he⟩ := agree_on_family ha hb h
  exact ⟨hf,entries_injective b (funext fun i => funext (he i))⟩

end Tune
end Milton.P8
