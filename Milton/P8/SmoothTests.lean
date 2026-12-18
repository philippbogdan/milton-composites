import Milton.P8.LocalTests

/-!
The common smooth family used before the final physical cube estimate.
V is an open periodic subset of the extreme phase. Small copies preserve
the load exactly and agree on each prescribed compact core, with a bound
on the whole cube that is independent of that core.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ}

structure Prepared (c : Cell d) (p : Phase) (D : Tensor d) (F : V d) (z : Field d)
    (V : Set (X d)) (ε : ℝ) (u : Field d) : Prop where
  continuous : Continuous u
  per : periodic c.lattice u
  cost : (∫ x in Vᶜ, quad D (u x) ∂c.avg) ≤ energy c D z + ε
  copies : ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖u x‖ ≤ B) ∧
    ∀ K : Set (X d), IsCompact K → K ⊆ openCube d →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ y : Field d, localTest p F y ∧ Continuous y ∧
        (∀ x ∈ K, y x = u (r⁻¹ • x)) ∧ ∀ x ∈ openCube d, ‖y x‖ ≤ B

def SmoothTests : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (p : Phase) (D : Tensor d), pd D →
  ∀ c : Cell d, c.avg (frontier c.solid) = 0 →
  ∀ (n m : ℕ) (F : Fin n → V d) (z : Fin n → Field d)
    (H : Fin m → V d) (y : Fin m → Field d),
    (∀ i, primal c p (F i) (z i)) → (∀ j, dual c p (H j) (y j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ V : Set (X d), IsOpen V ∧ periodic c.lattice (fun x => x ∈ V) ∧
      |c.avg.real Vᶜ - c.frac| ≤ ε ∧
      (∀ i, ∃ u, Prepared c p D (F i) (z i) V ε u) ∧
      ∀ j, ∃ u, Prepared c p.other D.inverse (H j) (y j) V ε u ∧ ∀ x ∈ V, u x = 0

end Milton.P8
