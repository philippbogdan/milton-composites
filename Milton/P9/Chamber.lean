import Milton.P9.Block

/-! An array of protected face columns. The displacement of a column
from its tile center is on one chosen tangent coordinate. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set
variable {d M : ℕ} {ι : Type}

abbrev Lane (d M : ℕ) (ι : Type) := Σ i : Fin d, FaceTile M i × ι

def anchor (t : Fin d → Fin d) (u : ι → ℝ) (j : Lane d M ι) : X d :=
  tileCenter j.1 j.2.1 M + u j.2.2 • Pi.single (t j.1) 1

def casing (i : Fin d) (o : X d) (w ρ : ℝ) : Set (X d) :=
  {x | |x i - o i| ≤ 6*w ∧ ∀ k ≠ i, |x k - o k| ≤ ρ}

def gap (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | (∀ k, x k ∈ Ioo (8*w) ((M:ℝ) + 8*w)) ∧ ∃ i, |x i - M| < w/4}

def tip (d M : ℕ) : X d := fun _ => (M:ℝ)

def port (t s : Fin d → Fin d) (u : ι → ℝ) (ρ : ℝ) (j : Lane d M ι) : X d :=
  anchor t u j + (2*ρ) • Pi.single (s j.1) 1

structure Chamber (t s : Fin d → Fin d) (u : ι → ℝ) (w ρ : ℝ) (M : ℕ) (U : Set (X d)) : Prop where
  openU : IsOpen U
  connected : IsConnected U
  inside : U ⊆ gap d M w
  corner : tip d M ∈ U
  ports : ∀ j : Lane d M ι, port t s u ρ j ∈ U
  free : ∀ j : Lane d M ι, Disjoint U (casing j.1 (anchor t u j) w ρ)
  separate : Pairwise fun j k : Lane d M ι =>
    Disjoint (casing j.1 (anchor t u j) w (2*ρ)) (casing k.1 (anchor t u k) w (2*ρ))
  fit : ∀ j : Lane d M ι, ∀ x ∈ casing j.1 (anchor t u j) w (2*ρ),
    ∀ k ≠ j.1, |x k - tileCenter j.1 j.2.1 0 k| ≤ 1/4
  leg : ∀ j : Lane d M ι, ∀ x ∈ segment ℝ (anchor t u j) (port t s u ρ j),
    x ∈ casing j.1 (anchor t u j) w (2*ρ) ∧ x j.1 = M

end Milton.P9
