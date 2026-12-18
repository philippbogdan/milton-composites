import Milton.Common.LayerTest
import Mathlib.Tactic.Module

/-!
Add one host layer while tracking a common family of responses. The index
can describe a single loading or all strains. The old material may already
be anisotropic, and no difference of elastic tensors is inverted.
-/

noncomputable section
namespace Milton.Bounds
open Milton.Elastic Set

variable {d : ℕ} {K : Frequency d} {p b m : Pair d} {r t α : ℝ}

def LayerSteps (P : ℝ → Set (Pair d)) (b : Pair d) : Prop :=
  ∀ r p, p ∈ P r → ∀ k : Frequency d, k ≠ 0 →
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ m ∈ P (t*r), layerOK p b m k t

/-- Each step adds a copy of the same host. The parameter is the
cumulative share of the original core. -/
inductive Coating (P : ℝ → Set (Pair d)) (a b : Pair d) : ℝ → Pair d → Prop where
  | start (ha : a ∈ P 1) : Coating P a b 1 a
  | step {r t : ℝ} {p m : Pair d} {k : Frequency d} (h : Coating P a b r p)
      (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
      (hm : m ∈ P (t*r)) (hl : layerOK p b m k t) : Coating P a b (t*r) m

variable {P : ℝ → Set (Pair d)} {a : Pair d}

theorem Coating.mem (hp : Coating P a b r p) : p ∈ P r := by
  cases hp with
  | start h => exact h
  | step _ _ _ hm _ => exact hm

theorem layerOK.coat (hl : layerOK p b m K t)
    (hp : inverses p.1 p.2) (hb : inverses b.1 b.2) (hm : inverses m.1 m.2)
    (E Z D : V d) (hE : p.1 E = b.1 E + r • Z)
    (hD : symbol .plus (frequency (cube d) K) D)
    (hZ : symbol .minus (frequency (cube d) K) (Z - b.1 D)) :
    m.1 (E + ((1-t)*r) • D) =
      b.1 (E + ((1-t)*r) • D) + (t*r) • Z := by
  let G := E + r • D
  have he : symbol .plus (frequency (cube d) K) (E-G) := by
    rw [show E-G = (-r) • D by unfold G; module, ← mem_symbolSpace]
    exact Submodule.smul_mem _ _ (mem_symbolSpace.mpr hD)
  have hj : symbol .minus (frequency (cube d) K) (p.1 E - b.1 G) := by
    have heq : p.1 E - b.1 G = r • (Z - b.1 D) := by
      unfold G
      rw [hE, map_add, map_smul]
      module
    rw [heq, ← mem_symbolSpace]
    exact Submodule.smul_mem _ _ (mem_symbolSpace.mpr hZ)
  have h := hl.response hp hb hm .plus E G he hj
  change m.1 (t • E + (1-t) • G) = t • p.1 E + (1-t) • b.1 G at h
  have hE' : E + ((1-t)*r) • D = t • E + (1-t) • G := by unfold G; module
  rw [hE', h, hE]
  simp only [map_add, map_smul]
  module

theorem coating_step {ι : Type*} (hs : LayerSteps P b)
    (hi : ∀ r, ∀ p ∈ P r, inverses p.1 p.2) (hb : inverses b.1 b.2)
    (hp : Coating P a b r p) (hr : 0 < r) (hα : 0 ≤ α) (hle : α ≤ r)
    (hk : K ≠ 0) (E Z D : ι → V d)
    (hE : ∀ i, p.1 (E i) = b.1 (E i) + r • Z i)
    (hD : ∀ i, symbol .plus (frequency (cube d) K) (D i))
    (hZ : ∀ i, symbol .minus (frequency (cube d) K) (Z i - b.1 (D i))) :
    ∃ m, Coating P a b (r-α) m ∧
      ∀ i, m.1 (E i + α • D i) = b.1 (E i + α • D i) + (r-α) • Z i := by
  let t := (r-α)/r
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hle) hr.le, (div_le_one hr).mpr (sub_le_self _ hα)⟩
  have he : t*r = r-α := div_mul_cancel₀ _ hr.ne'
  have hf : (1-t)*r = α := by rw [sub_mul, one_mul, he]; ring
  obtain ⟨m,hm,hl⟩ := hs r p hp.mem K hk t ht
  refine ⟨m,he ▸ hp.step hk ht hm hl,fun i => ?_⟩
  have h := hl.coat (hi r p hp.mem) hb (hi _ _ hm) _ _ _ (hE i) (hD i) (hZ i)
  rwa [he, hf] at h

end Milton.Bounds
