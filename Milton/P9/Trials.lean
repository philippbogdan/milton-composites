import Milton.Common.PartialDeriv
import Milton.P8.PorousFrame

/-!
# Common signatures for the planar and spatial frames

These are internal sufficient conditions. Each trial uses a single smooth
displacement and a family of smooth stresses. The stress supports are
contained in the same set on which the strain is bounded. The final solid
can be chosen as a regular sublevel set of that strain norm.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {d : ℕ}

def divStress (σ : Field d) (x : X d) (j : Fin d) : ℝ :=
  ∑ k, partialX k (fun t => (σ t).val (j,k)) x

def trialStrain (e : V d) (w : X d → X d) : Field d :=
  fun x => e + sym (jac w x)

structure Trial (e : V d) (B δ : ℝ) (L : Lattice d) (K : Set (X d))
    (w : X d → X d) : Prop where
  openK : IsOpen K
  inside : K ⊆ openPeriod L
  large : 1 - δ ≤ (periodMeasure L).real K
  smooth : ContDiff ℝ ∞ w
  per : periodic L w
  zero : ∀ x ∈ K, trialStrain e w x = 0
  recover : ∀ H : V d, ⟪e,H⟫_ℝ = 0 → ∃ y : Field d, ContDiff ℝ ∞ y ∧ periodic L y ∧
    (∫ x, y x ∂periodMeasure L) = H ∧ (∀ x i, divStress y x i = 0) ∧
    (∀ x ∈ K, y x = H) ∧ (∀ x, ‖y x‖ ≤ B * ‖H‖) ∧
    ∀ x, y x ≠ 0 → ‖trialStrain e w x‖ ≤ B

def TrialAvailable (e : V d) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∃ L K w, Trial e B δ L K w

/-- The physical period starts at a given point. -/
def shifted (L : Lattice d) (a : X d) : Set (X d) :=
  {x | x - a ∈ openPeriod L}

/-- Extend a compactly supported local field on a shifted period. -/
def lift {E : Type} (L : Lattice d) (a : X d) (f : X d → E) (x : X d) : E :=
  f (a + wrap L (x-a))

/-- Lattice vector through one face. -/
def periodStep (L : Lattice d) (i : Fin d) : X d := L (Pi.single i 1)

/-- Two compact stresses may use distinct translates of the same period.
The divergence equations express the direct and translated end loads. -/
structure Joint (L : Lattice d) (a : X d) (H : V d) (σ τ : Field d)
    (g : X d → X d) (f : Fin d → X d → X d) : Prop where
  central : ContDiff ℝ ∞ σ
  network : ContDiff ℝ ∞ τ
  central_support : tsupport σ ⊆ openPeriod L
  network_support : tsupport τ ⊆ shifted L a
  common : Continuous g
  upper : ∀ i, Continuous (f i)
  common_support : tsupport g ⊆ openPeriod L ∩ shifted L a
  upper_support : ∀ i, tsupport (f i) ⊆ openPeriod L
  upper_shift : ∀ i x, x ∈ tsupport (f i) → x + periodStep L i ∈ shifted L a
  div_central : ∀ x, divStress σ x = g x + ∑ i, f i x
  div_network : ∀ x, divStress τ x = -g x - ∑ i, f i (x - periodStep L i)
  flux : ∀ j k, ∑ i, periodStep L i k * (∫ x, f i x j) =
    volume.real (openPeriod L) * H.val (j,k)

end Milton.P9
