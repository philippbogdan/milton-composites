import Milton.P9.Trials
import Milton.P8.Exterior

/-!
# Straight segments available for joint insertion

For each retained stress the given equilibrium field is axial on the
specified straight subsegments. A single list of segments works for every
strain to be released. Only the end values of the displacements on the
segments matter. The body outside the segments can have arbitrary shape.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {d : ℕ}

def barBox (d : ℕ) : Set (X d) := Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ))

structure Bar (d : ℕ) where
  i : Fin d
  center : X d
  b : X d
  normal : b i = 1
  r : ℝ
  pos : 0 < r

namespace Bar
variable (q : Bar d)

def shear (z : X d) : X d := z + z q.i • (q.b - Pi.single q.i 1)
def point (z : X d) : X d := q.center + q.r • q.shear z
def region : Set (X d) := q.point '' barBox d

def profile (p : ℝ → ℝ) (z : X d) : V d :=
  (∏ j ∈ Finset.univ.erase q.i, p (z j)) •
    sym (fun j k => q.b j * q.b k)

def axial (p : ℝ → ℝ) (B : ℝ) (H : V d) (y : Field d) : Prop :=
  ∃ t : ℝ, |t| ≤ B * ‖H‖ ∧ ∀ z ∈ barBox d, y (q.point z) = t • q.profile p z

def ends (E : V d) (w : X d → X d) : Prop :=
  ∃ u v : X d, v ⬝ᵥ q.b = 0 ∧
    ∀ z ∈ barBox d,
      let x := q.point z
      let a := fun j => w x j + ∑ k, E.val (j,k) * x k
      (z q.i ≤ -3/4 → a = u) ∧ (3/4 ≤ z q.i → a = u + v)

end Bar

def inBar (L : Lattice d) (q : Bar d) (x : X d) : Prop :=
  ∃ n : Fin d → ℤ, x + L (fun j => ↑(n j)) ∈ q.region

structure BarFrame {ι : Type} [Fintype ι] (R : Submodule ℝ (V d)) (p : ℝ → ℝ)
    (B δ : ℝ) (c : Cell d) (K : Set (X d)) (a : X d) (q : ι → Bar d) : Prop where
  openK : IsOpen K
  inside : K ⊆ openPeriod c.lattice
  solidK : K ⊆ c.solid
  large : 1 - δ ≤ c.avg.real K
  finite : dimOK d → finiteInterface c
  stay : ∀ j, (q j).region ⊆ shifted c.lattice a
  separate : Pairwise fun j k => Disjoint (q j).region (q k).region
  clear : ∀ j, ∀ z ∈ interior (barBox d), (q j).point z ∉ c.solid
  slopes : ∀ j, ‖(q j).b‖ ≤ B
  small : (∑ j, (q j).r ^ d) ≤ δ * volume.real (openPeriod c.lattice)
  motion : ∀ E ∈ Rᗮ, ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ periodic c.lattice w ∧
    (∀ x ∈ c.solid, trialStrain E w x = 0) ∧ ∀ j, (q j).ends E w
  recover : ∀ H ∈ R, ∃ y : Field d, ContDiff ℝ ∞ y ∧ periodic c.lattice y ∧
    (∫ x, y x ∂c.avg) = H ∧ (∀ x i, divStress y x i = 0) ∧
    (∀ x ∈ K, y x = H) ∧ (∀ x, ‖y x‖ ≤ B * ‖H‖) ∧
    (∀ x, y x ≠ 0 → x ∈ c.solid ∨ ∃ j, inBar c.lattice (q j) x) ∧
    ∀ j, (q j).axial p B H y

def BarsAvailable (R : Submodule ℝ (V d)) : Prop :=
  ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ tsupport p ⊆ Ioo (-1:ℝ) 1 ∧
    (∫ s, p s) = 1 ∧ (∫ s, s * p s) = 0 ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (ι : Type) (_ : Fintype ι) (c : Cell d) (K : Set (X d)) (a : X d) (q : ι → Bar d),
      BarFrame R p B δ c K a q

end Milton.P9
