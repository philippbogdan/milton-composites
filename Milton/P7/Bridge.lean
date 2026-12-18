import Milton.Defs.P7

/-! Two periodic Hessians for a perforated inclusion. Entries are indexed
by column and then component. Centered second differences converge weakly
against all complex square-integrable tests. -/

noncomputable section
namespace Milton.P7

open MeasureTheory Filter
open scoped Topology InnerProductSpace

abbrev PlanePt := EuclideanSpace ℝ (Fin 2)
def dir (i : Fin 2) : PlanePt := EuclideanSpace.single i (1:ℝ)

def delta (v : PlanePt) (h : ℝ) (f : T → ℝ) (x : T) : ℝ :=
  (f (x + projected (h • v)) + f (x - projected (h • v)) - 2 * f x) / h^2

def WeakDiff (v : PlanePt) (F : Filter ℕ) (h : ℕ → ℝ) (f : ℕ → T → ℝ) (H' : H) : Prop :=
  ∀ g : H, Tendsto (fun n => ∫ x : T, (delta v (h n) (f n) x : ℂ) * star (g x))
    F (𝓝 ⟪g, H'⟫_ℂ)

def IsHess (D : Fin 2 → W) : Prop :=
  D 0 1 = D 1 0 ∧
  ∃ (F : Filter ℕ) (h : ℕ → ℝ) (f : ℕ → T → ℝ), NeBot F ∧
    (∀ n, 0 < h n) ∧ Tendsto h F (𝓝 0) ∧
    (∀ n, Continuous (f n)) ∧
    (∀ i, WeakDiff (dir i) F h f (D i i)) ∧
    WeakDiff (dir 0 + dir 1) F h f (D 0 0 + D 1 1 + (2:ℂ) • D 0 1)

def isoDiff (f : T → ℝ) (h : ℝ) (x : T) (z : ℝ) : Prop :=
  (∀ i, delta (dir i) h f x = z) ∧ delta (dir 0 + dir 1) h f x = 2*z

def trAt (D : Fin 2 → W) (x : T) : ℂ := (D 0 0) x + (D 1 1) x

def isoAt (D : Fin 2 → W) (x : T) (z : ℂ) : Prop :=
  ∀ i j, (D i j) x = if i = j then z else 0

/-- O is the filled body and s is the shell. Their difference contains
the cavities. Almost everywhere identities tolerate the null interfaces. -/
structure Contacts (s O : Set T) (U V : Fin 2 → W) : Prop where
  sub : s ⊆ O
  u : IsHess U
  v : IsHess V
  filled : ∀ᵐ x : T, x ∈ O → isoAt U x (9/34)
  exterior : ∀ᵐ x : T, x ∉ O → trAt U x = -(8/17) ∧ isoAt V x 0
  shell : ∀ᵐ x : T, x ∈ s → trAt V x = 15/32
  cavities : ∀ᵐ x : T, x ∈ O → x ∉ s → isoAt V x (-(17/64))

end Milton.P7
