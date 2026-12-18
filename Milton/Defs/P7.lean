import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Planar periodic cells in reciprocal lattice coordinates. All powers refer to
one area-normalized cell, with phase p on s and q elsewhere. Testing Fourier
modes gives the weak curl and divergence equations even at accumulating
interfaces. The closure below concerns tensors at a single pair of phases.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory
open scoped InnerProductSpace Classical

attribute [scoped instance] instMeasureSpaceUnitAddCircle

scoped instance unitMass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
  infer_instance

abbrev T := UnitAddTorus (Fin 2)
abbrev H := Lp ℂ 2 (volume : Measure T)
abbrev W := Fin 2 → H
abbrev Load := Fin 2 → ℂ
abbrev Tensor := Fin 2 → Fin 2 → ℂ
abbrev Reciprocal := (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)

def wave (A : Reciprocal) (k : Fin 2 → ℤ) (i : Fin 2) : ℂ :=
  ((A fun j => (k j : ℝ)) i : ℂ)

def coeff (k : Fin 2 → ℤ) (u : H) : ℂ :=
  ⟪UnitAddTorus.mFourierLp 2 k, u⟫_ℂ

def CurlFree (A : Reciprocal) (E : W) : Prop :=
  ∀ k, wave A k 0 * coeff k (E 1) = wave A k 1 * coeff k (E 0)

def DivFree (A : Reciprocal) (J : W) : Prop :=
  ∀ k, wave A k 0 * coeff k (J 0) + wave A k 1 * coeff k (J 1) = 0

def mean (E : W) (i : Fin 2) : ℂ := ∫ x : T, (E i) x

def act (Z : Tensor) (e : Load) (i : Fin 2) : ℂ := Z i 0 * e 0 + Z i 1 * e 1

def scalar (z : ℂ) : Tensor := fun i j => if i = j then z else 0

def Solves (A : Reciprocal) (s : Set T) (p q : ℂ) (e : Load) (E J : W) : Prop :=
  mean E = e ∧ CurlFree A E ∧ DivFree A J ∧
    ∀ i, ∀ᵐ x : T, (J i) x = (if x ∈ s then p else q) * (E i) x

def Effective (A : Reciprocal) (s : Set T) (p q : ℂ) (Z : Tensor) : Prop :=
  ∀ e, (∃ E J, Solves A s p q e E J) ∧
    ∀ E J, Solves A s p q e E J → mean J = act Z e

def admissible (p q : ℂ) : Prop :=
  (0 < p.re ∧ p.im = 0 ∧ 0 < q.re ∧ q.im = 0) ∨ (0 < p.im ∧ 0 < q.im)

def coatDen (k q : ℂ) (θ : ℝ) := 2 * q + (1 - (θ : ℂ)) * (k - q)

def coat (k q : ℂ) (θ : ℝ) := q + 2 * (θ : ℂ) * q * (k - q) / coatDen k q θ

def disk (p q : ℂ) := coat (coat q p (15/32)) q (8/17)

def DiskLaw (s : Set T) : Prop :=
  ∀ p q, admissible p q →
    coatDen q p (15/32) ≠ 0 ∧ coatDen (coat q p (15/32)) q (8/17) ≠ 0 ∧
    Effective (LinearEquiv.refl ℝ _) s p q (scalar (disk p q))

def metal : ℂ := -15 + Complex.I
def host : ℂ := 1 + Complex.I

def losses (Z : Tensor) (e : Fin 2 → ℝ) : ℝ :=
  e 0 * ((Z 0 0).im * e 0 + (Z 0 1).im * e 1) +
  e 1 * ((Z 1 0).im * e 0 + (Z 1 1).im * e 1)

def sharpBound : Prop :=
  ∀ Z ∈ closure {Z : Tensor | ∃ (A : Reciprocal) (s : Set T),
    MeasurableSet s ∧ volume.real s = 1/4 ∧ Effective A s metal host Z},
    ∃ e : Fin 2 → ℝ, e ≠ 0 ∧ losses Z e ≤ 4 * (e 0 ^ 2 + e 1 ^ 2)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def projected (x : Plane) : T := fun i => (x i : UnitAddCircle)

/-- A single open connected inclusion in a unit square. Closed convex
cavities accumulate only at the outer boundary. -/
def Inclusion (s : Set T) : Prop :=
  ∃ (O : Set Plane) (K : ℕ → Set Plane) (U : Set Plane),
    IsOpen O ∧ Convex ℝ O ∧ volume.real O = 8/17 ∧
    (∀ x ∈ closure O, ∀ i, -(1/2 : ℝ) < x i ∧ x i < 1/2) ∧
    (∀ i, IsClosed (K i) ∧ Convex ℝ (K i) ∧ (interior (K i)).Nonempty ∧ K i ⊆ O) ∧
    (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
    (∀ x ∈ O, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ {i | ¬Disjoint V (K i)}.Finite) ∧
    U = O \ (⋃ i, K i) ∧ IsOpen U ∧ IsPathConnected U ∧
    s = projected '' U ∧ MeasurableSet s ∧ volume.real s = 1/4

end Milton.P7
