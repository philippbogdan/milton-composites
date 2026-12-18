import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Equiv.Basic

/-!
The six joins of the quarter-volume example, in order of increasing scale.
P is the first phase, Q the second.  Ratios are z = ε₁ / ε₂.  Coordinates
in Fin 3 are numbered 0, 1, 2.  The turn constructor exchanges principal
axes.  The diagonal entries transform as for a quarter-turn.
-/

noncomputable section
namespace Milton.P6

inductive Tree where
  | P
  | Q
  | layer (i : Fin 3) (θ : ℝ) (U V : Tree)
  | turn (i j : Fin 3) (U : Tree)

open Tree

def depth : Tree → ℕ
  | P | Q => 0
  | layer _ _ U V => max (depth U) (depth V) + 1
  | turn _ _ U => depth U

def valid : Tree → Prop
  | P | Q => True
  | layer _ θ U V => 0 < θ ∧ θ < 1 ∧ valid U ∧ valid V
  | turn _ _ U => valid U

def frac : Tree → ℝ
  | P => 1
  | Q => 0
  | layer _ θ U V => θ * frac U + (1 - θ) * frac V
  | turn _ _ U => frac U

def slit (z : ℂ) : Prop := 0 < z.re ∨ z.im ≠ 0

/-- The one-pole arc, normalized by the second permittivity. -/
def K (f u : ℝ) (z : ℂ) : ℂ :=
  1 + (f : ℂ) * (z - 1) -
    (f : ℂ) * (1 - (f : ℂ)) * (z - 1)^2 / (3 * (1 + (u : ℂ) * (z - 1)))

def denom (θ : ℝ) (a b : ℂ) : ℂ := (θ : ℂ) * b + (1 - (θ : ℂ)) * a
def harm (θ : ℝ) (a b : ℂ) : ℂ := a * b / denom θ a b
def arith (θ : ℝ) (a b : ℂ) : ℂ := (θ : ℂ) * a + (1 - (θ : ℂ)) * b

/-- Harmonic normal entry and arithmetic tangential entries. -/
def eval : Tree → ℂ → Fin 3 → ℂ
  | P, z, _ => z
  | Q, _, _ => 1
  | layer i θ U V, z, k =>
    if k = i then
      harm θ (eval U z k) (eval V z k)
    else
      arith θ (eval U z k) (eval V z k)
  | turn i j U, z, k => eval U z (Equiv.swap i j k)

/-- Require the actual normal denominators throughout the hierarchy to be nonzero. -/
def Safe : Tree → ℂ → Prop
  | P, _ | Q, _ => True
  | layer i θ U V, z =>
    Safe U z ∧ Safe V z ∧ denom θ (eval U z i) (eval V z i) ≠ 0
  | turn _ _ U, z => Safe U z

def A : Tree := layer 2 (3/4) P Q
def B : Tree := layer 0 (2/3) Q A
def C : Tree := layer 1 (1/2) B A
def D : Tree := layer 2 (1/2) C Q
def E : Tree := layer 2 (1/3) (turn 2 0 D) (turn 2 1 D)
def six : Tree := layer 0 (1/2) E (turn 1 2 E)

/-- The seven earlier values of u at volume fraction one quarter, in increasing order
(the microstructures labelled CS1, CC1, LB1, LA2, L, CC2, CS2). -/
def hist : List ℝ := [1/4, 3/8, 7/16, 7/12, 3/4, 7/8, 11/12]

def onArc (f u : ℝ) : Prop := (1 - f) / 3 ≤ u ∧ u ≤ 1 - f / 3

end Milton.P6
