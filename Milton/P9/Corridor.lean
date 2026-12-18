import Milton.P9.Chamber
import Milton.P9.Sweep

/-!
# The chambers carrying small balance corrections

The index κ labels distinct rigid translations. A primary sweep
uses its label A j at the middle collar. A spoke joins labels a j
and b j. The loads to be corrected are in the compact K, while
the correction is supported in the larger open connected V.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set
variable {d M : ℕ} {κ ι γ : Type}

structure Corridor (t : Fin d → Fin d) (u : γ → ℝ) (w ρ B : ℝ)
    (A : Lane d M γ → κ) (i : ι → Fin d) (a b : ι → κ)
    (v : ℝ) (o : ι × Option (Fin d) → X d)
    (K V : κ → Set (X d)) : Prop where
  radius : 0 < v
  spoke : ∀ j, slab (i j.1) (o j) v B (-6) 6 ⊆ gap d M w
  free : ∀ j (l : Lane d M γ),
    Disjoint (slab (i j.1) (o j) v B (-6) 6) (casing l.1 (anchor t u l) w ρ)
  apart : Pairwise fun j j' => Disjoint (slab (i j.1) (o j) v B (-6) 6)
    (slab (i j'.1) (o j') v B (-6) 6)
  compact : ∀ k, IsCompact (K k)
  inside : ∀ k, K k ⊆ V k
  opened : ∀ k, IsOpen (V k)
  connected : ∀ k, IsConnected (V k)
  bounded : ∀ k, IsCompact (closure (V k))
  stay : ∀ k, closure (V k) ⊆ gap d M w
  separate : Pairwise fun k l => Disjoint (closure (V k)) (closure (V l))
  collar : ∀ j, slab j.1 (anchor t u j) w B (-1/8) (1/8) ⊆ K (A j)
  lower : ∀ j, slab (i j.1) (o j) v B (-6) (-3) ⊆ K (a j.1)
  upper : ∀ j, slab (i j.1) (o j) v B 3 6 ⊆ K (b j.1)
  primary : ∀ j k, ∀ x ∈ closure (V k), x ∈ casing j.1 (anchor t u j) w ρ →
    A j = k ∧ |x j.1 - anchor t u j j.1| ≤ w/4
  ends : ∀ j k, ∀ x ∈ closure (V k), x ∈ slab (i j.1) (o j) v B (-6) 6 →
    (a j.1 = k ∧ x (i j.1) - o j (i j.1) ≤ -(3/4)*v) ∨
    (b j.1 = k ∧ (3/4)*v ≤ x (i j.1) - o j (i j.1))

end Milton.P9
