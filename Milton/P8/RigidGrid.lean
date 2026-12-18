import Milton.P8.RigidReadings

/-!
The scaled lattice has period N. In dimension three the integer offsets
h(1,2,4) keep families on distinct lines of the periodic grid. All
coordinates use the supremum norm. The diagonal is an allowed direction.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic

variable {d k : ℕ}

def hub (d : ℕ) (h : Fin k) : X d :=
  fun i => (h.val : ℝ) * 2 ^ i.val

def periodVec (N : ℕ) (z : Fin d → ℤ) : X d :=
  (N : ℝ) • (fun i => (z i : ℝ))

def start (N : ℕ) (h : Fin k) (i : Dir d) (j : ℕ) (z : Fin d → ℤ) : X d :=
  hub d h + (j : ℝ) • step i + periodVec N z

def Along (a q x : X d) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖(x-a) - t • q‖ ≤ 1/100

def EndsAt (a q p : X d) : Prop := p = a ∨ p = a + q

/-- Nearby steps are identical or have a common endpoint. The two
observations then fall within the exact end neighborhoods. -/
def GridSeparation (d : ℕ) : Prop :=
  ∀ k N : ℕ, (d = 2 → k = 1) → 4*k+4 ≤ N →
    ∀ (h h' : Fin k) (i i' : Dir d) (j j' : Fin N) (z z' : Fin d → ℤ) (x y : X d),
      let a := start N h i j.val z
      let b := start N h' i' j'.val z'
      Along a (step i) x → Along b (step i') y → ‖x-y‖ ≤ 1/100 →
      h = h' ∧ ((a = b ∧ i = i') ∨
        ∃ p, EndsAt a (step i) p ∧ EndsAt b (step i') p ∧ ‖x-p‖ ≤ 1/4 ∧ ‖y-p‖ ≤ 1/4)

end Milton.P8.Rigid
