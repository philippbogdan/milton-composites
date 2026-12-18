import Milton.Common.PartialDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The bending displacement for the frame of Problem 9.
The second index of the gradient is the differentiation coordinate.
We use the sup norm on the input vectors and the Frobenius norm on strain. -/
noncomputable section
namespace Milton.Elastic.Frame
open Set Filter Topology
open scoped ContDiff
variable {d : ℕ}

/-- A rod's end profile, flat on neighborhoods of the two end faces. -/
structure Profile where
  ψ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ψ
  left : ∀ t, t ≤ 1/4 → ψ t = 0
  right : ∀ t, 3/4 ≤ t → ψ t = 1

/-- Coordinate along a rod, unit at height H. -/
def rodCoordinate (x₀ b : X d) (H : ℝ) (x : X d) :=
  (b ⬝ᵥ (x - x₀)) / (H * (b ⬝ᵥ b))

def dotMap (u : X d) : X d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => u ⬝ᵥ x
    map_add' := fun x y => dotProduct_add _ _ _
    map_smul' := fun c y => by rw [dotProduct_smul, RingHom.id_apply] }

theorem dot_smooth (x₀ u : X d) : ContDiff ℝ ∞ (fun x => u ⬝ᵥ (x - x₀)) :=
  (dotMap u).contDiff.comp (contDiff_id.sub contDiff_const)

theorem rodCoordinate_smooth (x₀ b : X d) (H : ℝ) :
    ContDiff ℝ ∞ (rodCoordinate x₀ b H) := by
  unfold rodCoordinate
  simp only [div_eq_mul_inv]
  exact (dot_smooth x₀ b).mul contDiff_const

theorem dot_partial (x₀ u x : X d) (j : Fin d) :
    partialX j (fun y => u ⬝ᵥ (y - x₀)) x = u j := by
  have h : HasFDerivAt (fun y => u ⬝ᵥ (y - x₀)) (dotMap u) x :=
    (dotMap u).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  rw [partialX, h.fderiv]
  exact dotProduct_single_one u j

theorem rodCoordinate_partial (x₀ b : X d) (H : ℝ) (x : X d) (j : Fin d) :
    partialX j (rodCoordinate x₀ b H) x = b j / (H * (b ⬝ᵥ b)) := by
  unfold rodCoordinate
  simp only [div_eq_mul_inv]
  rw [partialX_mul (dot_smooth _ _) contDiff_const, dot_partial, partialX_const]
  ring

theorem smooth_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) :=
  (hφ.fderiv_right (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))

theorem chain_partial {φ : ℝ → ℝ} {f : X d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (j : Fin d) (x : X d) :
    partialX j (φ ∘ f) x = deriv φ (f x) * partialX j f x := by
  have h := (hφ.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt
  rw [partialX, h.fderiv]
  rfl

/-- Symmetric rank-one tensor b ⊗ b in stress coordinates. -/
def axial (b : X d) : V d := sym (fun i j => b i * b j)

@[simp] theorem axial_entry (b : X d) (i j : Fin d) : (axial b).val (i,j) = b i * b j := by
  change (b i * b j + b j * b i) / 2 = _
  ring

namespace Profile

variable (p : Profile) (x₀ u₀ b v : X d) (H : ℝ)

/-- Smooth displacement in an entire neighborhood of a rod. Here v is the
difference of the two end translations and H is the height of the rod. -/
def bend (x : X d) (i : Fin d) : ℝ :=
  u₀ i + (p.ψ ∘ rodCoordinate x₀ b H) x * v i -
    (deriv p.ψ ∘ rodCoordinate x₀ b H) x * (v ⬝ᵥ (x - x₀)) * (b i / (H * (b ⬝ᵥ b)))

theorem bend_smooth : ContDiff ℝ ∞ (p.bend x₀ u₀ b v H) := by
  apply contDiff_pi.mpr
  intro i
  have hc := rodCoordinate_smooth x₀ b H
  exact (contDiff_const.add ((p.smooth.comp hc).mul contDiff_const)).sub
    ((((smooth_deriv p.smooth).comp hc).mul (dot_smooth x₀ v)).mul contDiff_const)

theorem bend_jac (x : X d) (i j : Fin d) :
    jac (p.bend x₀ u₀ b v H) x i j =
    deriv p.ψ (rodCoordinate x₀ b H x) * (b j * v i - b i * v j) / (H * (b ⬝ᵥ b)) -
    deriv (deriv p.ψ) (rodCoordinate x₀ b H x) * (v ⬝ᵥ (x - x₀)) * b i * b j /
      (H * (b ⬝ᵥ b))^2 := by
  have hc := rodCoordinate_smooth x₀ b H
  have hf := p.smooth.comp hc
  have hg := (smooth_deriv p.smooth).comp hc
  have hv := dot_smooth x₀ v
  rw [jac_entry ((p.bend_smooth x₀ u₀ b v H).of_le (by simp))]
  change partialX j (fun y => p.bend x₀ u₀ b v H y i) x = _
  unfold bend
  rw [partialX_sub (contDiff_const.add (hf.mul contDiff_const))
      ((hg.mul hv).mul contDiff_const),
    partialX_add contDiff_const (hf.mul contDiff_const), partialX_mul hf contDiff_const,
    partialX_mul (hg.mul hv) contDiff_const, partialX_mul hg hv,
    chain_partial p.smooth hc, chain_partial (smooth_deriv p.smooth) hc,
    dot_partial, rodCoordinate_partial]
  simp only [partialX_const, Function.comp_apply]
  ring

/-- The skew first-derivative terms vanish from the strain. -/
theorem bend_strain (x : X d) :
    sym (jac (p.bend x₀ u₀ b v H) x) =
      (-deriv (deriv p.ψ) (rodCoordinate x₀ b H x) * (v ⬝ᵥ (x - x₀)) /
        (H * (b ⬝ᵥ b))^2) • axial b := by
  apply Subtype.ext
  ext ⟨i,j⟩
  change (jac (p.bend x₀ u₀ b v H) x i j + jac (p.bend x₀ u₀ b v H) x j i) / 2 =
    _ * (axial b).val (i,j)
  rw [bend_jac, bend_jac, axial_entry]
  ring


theorem left_flat {t : ℝ} (ht : t < 1/4) : p.ψ =ᶠ[𝓝 t] fun _ => 0 :=
  (eventually_lt_nhds ht).mono fun x hx => p.left x hx.le

theorem right_flat {t : ℝ} (ht : 3/4 < t) : p.ψ =ᶠ[𝓝 t] fun _ => 1 :=
  (eventually_gt_nhds ht).mono fun x hx => p.right x hx.le

theorem second_flat {t c : ℝ} (h : p.ψ =ᶠ[𝓝 t] fun _ => c) :
    deriv (deriv p.ψ) t = 0 := by
  have hz : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun x => deriv_const x c
  rw [h.deriv.deriv_eq, hz, deriv_const]

theorem second_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv (deriv p.ψ) t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)/4) (b := 3/4)).exists_bound_of_continuousOn
    (smooth_deriv (smooth_deriv p.smooth)).continuous.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t
  rcases lt_or_ge t (1/4) with hl | hl
  · rw [p.second_flat (p.left_flat hl), norm_zero]
    exact le_max_left _ _
  rcases lt_or_ge (3/4) t with hr | hr
  · rw [p.second_flat (p.right_flat hr), norm_zero]
    exact le_max_left _ _
  exact (hC t ⟨hl,hr⟩).trans (le_max_right _ _)

/-- Entire rod end neighborhoods can be pasted to translations. -/
theorem bend_lower {x : X d} (hx : rodCoordinate x₀ b H x < 1/4) :
    p.bend x₀ u₀ b v H =ᶠ[𝓝 x] fun _ => u₀ := by
  have hh := (rodCoordinate_smooth x₀ b H).continuous.continuousAt (x := x)
  filter_upwards [hh.eventually (eventually_lt_nhds hx)] with y hy
  funext i
  simp only [bend, Function.comp_apply, p.left _ hy.le, (p.left_flat hy).deriv_eq,
    deriv_const, zero_mul, add_zero, sub_zero]

theorem bend_upper {x : X d} (hx : 3/4 < rodCoordinate x₀ b H x) :
    p.bend x₀ u₀ b v H =ᶠ[𝓝 x] fun _ => u₀ + v := by
  have hh := (rodCoordinate_smooth x₀ b H).continuous.continuousAt (x := x)
  filter_upwards [hh.eventually (eventually_gt_nhds hx)] with y hy
  funext i
  simp only [bend, Function.comp_apply, p.right _ hy.le, (p.right_flat hy).deriv_eq,
    deriv_const, zero_mul, one_mul, sub_zero, Pi.add_apply]

/-- The bending constant is independent of the center, initial translation,
axial position, subpatch width and number of subdivisions. -/
theorem strain_bound (hv : v ⬝ᵥ b = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ u₀ ξ : X d) (z : ℝ),
      ‖sym (jac (p.bend x₀ u₀ b v H) (x₀ + ξ + z • b))‖ ≤ C * ‖ξ‖ := by
  obtain ⟨K,hK,hψ⟩ := p.second_bound
  let a := ‖(H * (b ⬝ᵥ b))^2‖
  refine ⟨K * ‖dotMap v‖ / a * ‖axial b‖,
    mul_nonneg (div_nonneg (mul_nonneg hK (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _), ?_⟩
  intro c u ξ z
  have ht : v ⬝ᵥ (c + ξ + z • b - c) = v ⬝ᵥ ξ := by
    rw [dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul, hv, smul_zero]
    ring
  rw [p.bend_strain, ht, norm_smul, norm_div, norm_mul, norm_neg]
  calc
    _ ≤ (K * (‖dotMap v‖ * ‖ξ‖) / a) * ‖axial b‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (hψ _) ((dotMap v).le_opNorm ξ) (norm_nonneg _) hK
    _ = _ := by ring

end Profile
end Milton.Elastic.Frame
