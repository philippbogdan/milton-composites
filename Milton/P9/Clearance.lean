import Milton.P9.Chamber
import Milton.P9.Packets
import Milton.P9.Orbit

/-!
# Relative positions in adjacent copies of a cubic period

The primary columns cross just one pair of matching faces. Their narrow
central portions miss every copy of the bulk. The gap containing the
balancing corridors also misses it.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set
variable {d M : ℕ} {γ : Type}

def baseShift (d : ℕ) (w : ℝ) : X d := fun _ => 8*w

structure Clearance (L : Lattice d) (t : Fin d → Fin d) (u : γ → ℝ)
    (w ρ : ℝ) (M : ℕ) : Prop where
  bulk_compact : IsCompact (bulk d M w)
  bulk_inside : bulk d M w ⊆ openPeriod L
  core_inside : core d M w ⊆ bulk d M w
  gap_inside : gap d M w ⊆ shifted L (baseShift d w)
  gap_clear : Disjoint (gap d M w) (orbit L (bulk d M w))
  center : ∀ j : Lane d M γ, anchor t u j j.1 = M
  primary : ∀ j : Lane d M γ,
    casing j.1 (anchor t u j) w ρ ⊆ shifted L (baseShift d w)
  core_clear : ∀ j : Lane d M γ,
    Disjoint (casing j.1 (anchor t u j) w ρ) (orbit L (core d M w))
  contact : ∀ j : Lane d M γ, ∀ x ∈ bulk d M w, ∀ n : Fin d → ℤ,
    let y := L (fun i => ↑(n i))
    let z := x + y
    z ∈ casing j.1 (anchor t u j) w ρ →
      (y = 0 ∧ z j.1 - M ≤ -(3/4)*w) ∨
      (y = step M j.1 ∧ (3/4)*w ≤ z j.1 - M)
  center_clear : ∀ j : Lane d M γ, ∀ x ∈ casing j.1 (anchor t u j) w ρ,
    |x j.1 - M| < (3/4)*w → x ∉ orbit L (bulk d M w)

end Milton.P9
