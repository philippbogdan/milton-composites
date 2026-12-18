import Milton.Defs.P6Cell

/-!
Problem 3. A common-contrast test using finitely many Fourier modes.

The cell problem is the exact complex weak equation of P6Cell. The approximating
tensors need not be scalar. Their limit must act as s(z) times the identity
for all applied fields, locally uniformly on the slit plane.

In the test, each finite trial has finitely many complex coefficients.
All integrals of trigonometric polynomials take the constant coefficient.
The bounds on the real part of the common mask are polynomial inequalities
on three unit circles after replacing negative powers by conjugate powers.
-/

noncomputable section
namespace Milton.P3

open MeasureTheory Filter Milton.P6
open scoped Topology InnerProductSpace Classical Milton.P6

abbrev Vec := Fin 3 → ℂ
abbrev Freq := Fin 3 → ℤ
abbrev Field := Fin 3 → C(T, ℂ)
abbrev Reading := ℂ × Vec

def Ω : Set ℂ := {z | slit z}

/-- One binary material of exact fraction f per stage for every contrast and load. -/
def Realizes (f : ℝ) (s : ℂ → ℂ) : Prop :=
  ∃ A : ℕ → Set T, (∀ n, MeasurableSet (A n) ∧ volume.real (A n) = f) ∧
    ∀ e : Vec, ∃ E J : ℕ → ℂ → W,
      (∀ n z, z ∈ Ω → Solves (A n) z e (E n z) (J n z)) ∧
      ∀ i, TendstoLocallyUniformlyOn (fun n z => mean (J n z) i)
        (fun z => s z * e i) atTop Ω

def wave (k : Freq) (a : Vec) : Field := fun i => a i • UnitAddTorus.mFourier k

def voltage : Submodule ℂ Field :=
  Submodule.span ℂ (Set.range (fun k : Freq => wave k fun i => (k i : ℂ)))

def balanced : Submodule ℂ Field :=
  Submodule.span ℂ {u | ∃ (k : Freq) (a : Vec), (∑ i, (k i : ℂ) * a i) = 0 ∧ u = wave k a}

/-- A simultaneous trial of one electric field and one current. -/
structure Trial where
  E : Field
  J : Field

def Trial.Fits (u : Trial) (s : ℂ → ℂ) (r : Reading) (ε : ℝ) : Prop :=
  u.E - wave 0 r.2 ∈ voltage ∧ u.J ∈ balanced ∧
    ∀ i, ‖(∫ x : T, u.J i x) - s r.1 * r.2 i‖ < ε

/-- The squared constitutive error if the local phase conductivity is c. -/
def Trial.cost (u : Trial) (c : ℂ) (x : T) : ℝ :=
  ∑ i, ‖u.J i x - c * u.E i x‖ ^ 2

/-- One real mask of mean f. Only its real part enters the conditions. -/
def Mask (f : ℝ) (p : C(T, ℂ)) : Prop :=
  p ∈ Submodule.span ℂ (Set.range UnitAddTorus.mFourier) ∧
  (∀ x, (p x).re ∈ Set.Icc (0 : ℝ) 1) ∧ (∫ x : T, (p x).re) = f

/-- Every finite list of simultaneous experiments admits a finite certificate.
The single mask is shared across the entire list. -/
def Test (f : ℝ) (s : ℂ → ℂ) : Prop :=
  ∀ (D : Finset Reading), (∀ r ∈ D, r.1 ∈ Ω) →
    ∀ ε : ℝ, 0 < ε → ∃ (p : C(T, ℂ)) (u : Reading → Trial), Mask f p ∧
      (∀ r ∈ D, (u r).Fits s r ε) ∧
      (∑ r ∈ D, ∫ x : T,
          (1 - (p x).re) * (u r).cost 1 x + (p x).re * (u r).cost r.1 x) < ε

end Milton.P3
