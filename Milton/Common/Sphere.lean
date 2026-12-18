import Milton.Common.Gamma
import Milton.P14.Singular
import Mathlib.Tactic.FinCases

/-!
A positive finite quadrature is specified by two identities. The first
tests two arbitrary linear forms on a unit direction. The second tests two
quadratic forms. There are no square roots in the integer-normal version.
-/

noncomputable section
namespace Milton.Bounds.Spherical
open Milton.Elastic Milton.Bounds.IsotropicPhase Milton.P8 Milton.P14
open scoped InnerProductSpace

variable {d N : ℕ}

def dot (u v : X d) := ∑ i, u i * v i

def axis (k : Frequency d) := frequency (cube d) k

structure Design (d N : ℕ) where
  cost : Fin N → ℝ
  freq : Fin N → Frequency d
  pos : ∀ j, 0 < cost j
  mass : ∑ j, cost j = 1
  nonzero : ∀ j, freq j ≠ 0
  second : ∀ v w : X d,
    (∑ j, cost j * ((lengthSq (axis (freq j)))⁻¹ *
      (dot v (axis (freq j)) * dot w (axis (freq j))))) = (d:ℝ)⁻¹ * dot v w
  fourth : ∀ X Y : V d,
    (∑ j, cost j * (contraction (axis (freq j)) X / (lengthSq (axis (freq j)))^2 *
      contraction (axis (freq j)) Y)) =
        ((d:ℝ)*((d:ℝ)+2))⁻¹ * (2 * ⟪X,Y⟫_ℝ + trace X * trace Y)

theorem inner_normalPart (n : X d) (X Y : V d) :
    ⟪normalPart n X, Y⟫_ℝ =
      (lengthSq n)⁻¹ * ∑ i, traction n X i * traction n Y i := by
  rw [normalPart, tensor_inner_smul_left]
  have he (i j : Fin d) :
      (sym (fun i j => traction n X i * n j)).val (i,j) =
        (traction n X i * n j + n i * traction n X j) / 2 := by
    change (traction n X i * n j + traction n X j * n i) / 2 = _
    rw [mul_comm (traction n X j)]
  rw [inner_strainJump he]
  rfl

theorem inner_dyad (n : X d) (Y : V d) : ⟪normalDyad n,Y⟫_ℝ = contraction n Y := by
  have he (i j : Fin d) : (normalDyad n).val (i,j) = (n i * n j + n i * n j) / 2 := by
    rw [normalDyad_apply]
    ring
  rw [inner_strainJump he]
  unfold contraction traction
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem avg_normalPart (D : Design d N) (X : V d) :
    ∑ j, D.cost j • normalPart (axis (D.freq j)) X = (d : ℝ)⁻¹ • X := by
  apply ext_inner_right ℝ
  intro Y
  rw [sum_inner, tensor_inner_smul_left, inner_eq_sum X Y]
  simp_rw [tensor_inner_smul_left, inner_normalPart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact D.second (fun m => X.val (i,m)) (fun m => Y.val (i,m))

theorem avg_axialPart (D : Design d N) (X : V d) :
    ∑ j, D.cost j • axialPart (axis (D.freq j)) X =
      ((d:ℝ)*((d:ℝ)+2))⁻¹ • ((2:ℝ) • X + trace X • eye d) := by
  apply ext_inner_right ℝ
  intro Y
  simp only [sum_inner, axialPart, tensor_inner_smul_left, inner_dyad, inner_add_left, eye_inner]
  exact D.fourth X Y

theorem avg_gamma (D : Design d N) (b h : ℝ) (X : V d) :
    ∑ j, D.cost j • gamma b h (axis (D.freq j)) X =
      (2/b) • ((d:ℝ)⁻¹ • X -
        ((d:ℝ)*((d:ℝ)+2))⁻¹ • ((2:ℝ) • X + trace X • eye d)) +
      h⁻¹ • ((d:ℝ)*((d:ℝ)+2))⁻¹ • ((2:ℝ) • X + trace X • eye d) := by
  rw [← avg_normalPart D X, ← avg_axialPart D X, ← Finset.sum_sub_distrib,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gamma]
  module

theorem gamma_coeffs (hd : d = 2 ∨ d = 3) {κ μ : ℝ} (hk : 0 < κ) (hm : 0 < μ) :
    let h := κ + bulkShift d μ
    let b := 2 * μ
    let u := ((d:ℝ)*((d:ℝ)+2))⁻¹
    let a' := (d*h)⁻¹
    let b' := (2*(μ+shearShift d κ μ))⁻¹
    (2/b)*((d:ℝ)⁻¹-2*u)+h⁻¹*(2*u) = b' ∧
      h⁻¹*u-(2/b)*u = (a'-b')/d := by
  rcases hd with rfl|rfl <;> norm_num [bulkShift,shearShift] <;>
    constructor <;> field_simp <;> ring

theorem avg_gamma_law (D : Design d N) (hd : d = 2 ∨ d = 3)
    {κ μ : ℝ} (hk : 0 < κ) (hm : 0 < μ) (X : V d) :
    ∑ j, D.cost j • gamma (2*μ) (κ+bulkShift d μ) (axis (D.freq j)) X =
      law d (d*(κ+bulkShift d μ))⁻¹ (2*(μ+shearShift d κ μ))⁻¹ X := by
  obtain ⟨hc,hi⟩ := gamma_coeffs hd hk hm
  rw [avg_gamma, law_apply]
  rw [show ∀ a b : ℝ, (a-b)*trace X/d = ((a-b)/d)*trace X by intro a b; ring,
    ← hi, ← hc]
  module

end Milton.Bounds.Spherical
