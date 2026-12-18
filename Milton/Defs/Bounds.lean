import Milton.Defs.Elastic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
Effective tensors and four variational supports for Problems 13 and 14.
The tensor closure uses all actual periodic cells. The independent support
formula uses finite Fourier sums on the unit cube. Neither an unknown
effective tensor nor an assumption of isotropy enters that minimization.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

attribute [scoped instance] instMeasureSpaceUnitAddCircle

scoped instance unitMass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
  infer_instance

abbrev T (d : ℕ) := UnitAddTorus (Fin d)
abbrev Wave (d : ℕ) := T d → V d
abbrev Pair (d : ℕ) := Tensor d × Tensor d

variable {d : ℕ}

/-- A sign selects strain with stiffness (+) or stress with compliance (−).
It is chosen separately for the bulk experiment and the shear experiments. -/
inductive Sign where
  | plus
  | minus
  deriving DecidableEq

def power : Sign → ℝ → ℝ
  | .plus, t => t
  | .minus, t => t⁻¹

def pick (p : Pair d) : Sign → Tensor d
  | .plus => p.1
  | .minus => p.2

def inverses (C S : Tensor d) : Prop :=
  pd C ∧ pd S ∧ ∀ F, S (C F) = F ∧ C (S F) = F

def hydro (d : ℕ) : V d :=
  sym (fun i j => if i = j then (Real.sqrt d)⁻¹ else 0)

def q (d : ℕ) : ℕ := d * (d + 1) / 2 - 1

/-- Together with I / √d these are an orthonormal basis of Sym(d). -/
structure Loads (d : ℕ) where
  dev : Fin (q d) → V d
  traceless : ∀ i, trace (dev i) = 0
  ortho : ∀ i j, ⟪dev i, dev j⟫_ℝ = if i = j then 1 else 0
  complete : ∀ F : V d,
    F = ⟪hydro d, F⟫_ℝ • hydro d + ∑ i, ⟪dev i, F⟫_ℝ • dev i

/-- One and the same density supplies the local costs at all loads.
The layout uses unit period coordinates. K separately specifies the
reciprocal lattice, with physical period basis K⁻ᵀ. -/
abbrev Density (d : ℕ) := Sign → T d → V d → ℝ
abbrev Family (d : ℕ) := Density d → Prop
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def rotation (R : Mat d) : Prop := R.transpose * R = 1 ∧ R.det = 1

/-- Express a strain or stress in crystal coordinates as Rᵀ F R. -/
def pullback (R : Mat d) (F : V d) : V d :=
  sym (fun i j => ∑ k, ∑ l, R k i * F.val (k,l) * R l j)

/-- Arbitrary measurable periodic orientation of one positive crystal.
There is no distributional restriction on the axes. -/
def crystal (C S : Tensor d) : Family d := fun W =>
  ∃ R : T d → Mat d, (∀ x, rotation (R x)) ∧
    (∀ i j, AEStronglyMeasurable (fun x => R x i j) volume) ∧
    W = fun σ x F => quad (if σ = .plus then C else S) (pullback (R x) F)

/-- Stiffness eigenvalues dκ, 2μ, with reciprocals for compliance. -/
def isoCost (κ μ : ℝ) (σ : Sign) (F : V d) : ℝ :=
  let a := trace F ^ 2 / (d : ℝ)
  power σ (d * κ) * a + power σ (2 * μ) * (⟪F, F⟫_ℝ - a)

/-- A measurable first phase at the exact fraction f, common to every
strain and stress. Both phases have finite strictly positive moduli. -/
def twoPhase (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f : ℝ) : Family d := by
  classical
  exact fun W => ∃ s : Set (T d), NullMeasurableSet s volume ∧ volume.real s = f ∧
    W = fun σ x F =>
      if x ∈ s then isoCost κ₁ μ₁ σ F else isoCost κ₂ μ₂ σ F

abbrev Frequency (d : ℕ) := Fin d → ℤ

/-- Physical frequency ν, with the common factor 2π removed. -/
def frequency (K : Lattice d) (k : Frequency d) : X d :=
  K (fun i => (k i : ℝ))

def symbol (σ : Sign) (ν : X d) (P : V d) : Prop :=
  match σ with
  | .plus => ∃ a : X d, ∀ i j,
    P.val (i,j) = (a i * ν j + ν i * a j) / 2
  | .minus => ∀ i, ∑ j, P.val (i,j) * ν j = 0

def mode (k : Frequency d) (b : Bool) (x : T d) : ℝ :=
  if b then (UnitAddTorus.mFourier k x).im else (UnitAddTorus.mFourier k x).re

/-- The algebraic span uses only finite Fourier sums. Nonconstant
coefficients are compatible strains or divergence-free stresses. -/
def modes (K : Lattice d) (σ : Sign) : Submodule ℝ (Wave d) :=
  Submodule.span ℝ {z | ∃ (k : Frequency d) (b : Bool) (P : V d),
    k ≠ 0 ∧ symbol σ (frequency K k) P ∧ z = fun x => mode k b x • P}

def trial (K : Lattice d) (σ : Sign) (F : V d) (z : Wave d) : Prop :=
  (z - fun _ => F) ∈ modes K σ

def cube (d : ℕ) : Lattice d := ContinuousLinearEquiv.refl ℝ (X d)

/-- One physical layout supplies both energies, at all loads.
Use the infimum over all finite Fourier trials on the actual lattice. -/
def effective (K : Lattice d) (W : Density d) (p : Pair d) : Prop :=
  inverses p.1 p.2 ∧ ∀ σ F,
    IsGLB {r : ℝ | ∃ z, trial K σ F z ∧ Integrable (fun x => W σ x (z x)) volume ∧
      r = ∫ x, W σ x (z x)} (quad (pick p σ) F)

/-- No layout may be discarded by a failed existence or duality test. -/
def realizesAll (A : Family d) : Prop :=
  ∀ W, A W → ∀ K, ∃ p, effective K W p

/-- Product of operator norm topologies. Both responses use the same cells. -/
def pairs (A : Family d) : Set (Pair d) :=
  closure {p | ∃ K W, A W ∧ effective K W p}

/-- Isotropy is imposed only after closure. -/
def admitted (A : Family d) (K M : ℝ) : Prop :=
  ∃ p ∈ pairs A, isotropic p.1 K M

def mixed (W : Density d) (ε η : Sign) (r : ℝ)
    (z : Wave d) (y : Fin (q d) → Wave d) (x : T d) : ℝ :=
  r * W ε x (z x) + (∑ i, W η x (y i x)) / (q d : ℝ)

/-- The support problem. W is chosen only once per tuple of fields.
It serves both signs, the hydrostatic load and all q deviators. -/
def costs (A : Family d) (B : Loads d) (ε η : Sign) (r : ℝ) : Set ℝ :=
  {v | ∃ W z y, A W ∧ trial (cube d) ε (hydro d) z ∧
    (∀ i, trial (cube d) η (B.dev i) (y i)) ∧
    Integrable (mixed W ε η r z y) volume ∧
    v = ∫ x, mixed W ε η r z y x}

/-- r is unbounded, including at an extreme bulk. -/
def cuts (H : Sign → Sign → ℝ → ℝ) (η : Sign) (a : ℝ) : Set ℝ :=
  {v | ∃ (ε : Sign) (r : ℝ), 0 ≤ r ∧ v = H ε η r - r * power ε a}

/-- Both sharp shear bounds and every intermediate value at every bulk.
IsGLB and IsLUB specify actual finite extrema of the real order, with
no tacit defaults for empty, unbounded or unattained extrema. -/
def sharp (A : Family d) (lo hi : ℝ) : Prop :=
  realizesAll A ∧ 0 < lo ∧ lo ≤ hi ∧ Nonempty (Loads d) ∧
  (∀ K M, admitted A K M → K ∈ Icc lo hi) ∧
  ∀ B : Loads d, ∃ H : Sign → Sign → ℝ → ℝ,
    (∀ ε η r, 0 ≤ r → IsGLB (costs A B ε η r) (H ε η r)) ∧
    ∀ K ∈ Icc lo hi, ∃ L : Sign → ℝ,
      (∀ η, 0 < L η ∧ IsLUB (cuts H η (d * K)) (L η)) ∧
      L .plus / 2 ≤ 1 / (2 * L .minus) ∧
      ∀ M, admitted A K M ↔ M ∈ Icc (L .plus / 2) (1 / (2 * L .minus))

/-- Shifted harmonic mean at the specified phase-1 fraction. -/
def shifted (f x y s : ℝ) : ℝ :=
  (f / (x + s) + (1 - f) / (y + s))⁻¹ - s

def bulkShift (d : ℕ) (μ : ℝ) : ℝ := 2 * ((d : ℝ) - 1) * μ / d

def shearShift (d : ℕ) (κ μ : ℝ) : ℝ :=
  if d = 2 then κ * μ / (κ + 2 * μ)
  else μ * (9 * κ + 8 * μ) / (6 * (κ + 2 * μ))

end Milton.Bounds
