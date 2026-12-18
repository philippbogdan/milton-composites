import Milton.P4.Sample
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
A finite stopping principle. If a terminal cost has negative mean, a
child of negative mean can be chosen. The whole segment to this child
has negative mean. A threshold at which the cost has nonnegative mean
can therefore never be met. This avoids introducing a stopped space.
-/
noncomputable section
namespace Milton.P4
open Set

variable {V α : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Passage (safe hit : V → Prop) : Prop :=
  ∀ γ : ℝ → V, Continuous γ → safe (γ 0) →
    (∀ u ∈ Icc (0:ℝ) 1, ¬ hit (γ u)) → safe (γ 1)

omit [NormedSpace ℝ V] in
theorem passage_lt {g : V → ℝ} (hg : Continuous g) (r : ℝ) :
    Passage (fun x => g x < r) (fun x => g x = r) := by
  intro γ hγ h0 hav
  by_contra! h1
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one
    (hg.comp hγ).continuousOn (show r ∈ Icc (g (γ 0)) (g (γ 1)) from ⟨h0.le, h1⟩)
  exact hav u hu he

namespace Sample

/-- Closure of a class of finite mixtures under subtrees and changes
of the top share. The normal stays the same during a change of share. -/
def Hereditary (K : Sample α → Prop) : Prop :=
  ∀ {θ : ℝ} {l r}, K (mix θ l r) →
    0 ≤ θ ∧ θ ≤ 1 ∧ K l ∧ K r ∧ ∀ z ∈ Icc (0:ℝ) 1, K (mix z l r)

theorem E_pair {W : Type} [AddCommGroup W] [Module ℝ W]
    (s : Sample α) (f : α → V) (g : α → W) :
    s.E (fun i => (f i, g i)) = (s.E f, s.E g) := by
  induction s with
  | atom => rfl
  | mix θ l r il ir => rw [E, E, E, il, ir]; rfl

theorem cut {K : Sample α → Prop} (hK : Hereditary K)
    {safe hit : V → Prop} (hpass : Passage safe hit)
    {data : α → V} {cost : α → ℝ}
    (hleaf : ∀ i, K (atom i) → safe (data i) → 0 ≤ cost i)
    (hhit : ∀ s : Sample α, K s → hit (s.E data) → 0 ≤ s.E cost)
    {s : Sample α} (hs : K s) (hstart : safe (s.E data)) : 0 ≤ s.E cost := by
  induction s with
  | atom i => exact hleaf i hs hstart
  | mix θ l r il ir =>
    obtain ⟨hθ, hθ', hl, hr, hmix⟩ := hK hs
    by_contra! hneg
    have follow (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1)
        (hn : (mix z l r).E cost < 0) : safe ((mix z l r).E data) := by
      let p : ℝ → ℝ := fun x => (1-x)*θ+x*z
      let γ : ℝ → V := fun x => p x • l.E data + (1-p x) • r.E data
      have hp₀ : p 0 = θ := by simp [p]
      have hp₁ : p 1 = z := by simp [p]
      have hγ : Continuous γ := by unfold γ p; fun_prop
      have he (u : ℝ) : γ u = (mix (p u) l r).E data := rfl
      have hzero : safe (γ 0) := by rw [he, hp₀]; exact hstart
      suffices safe (γ 1) by rwa [he, hp₁] at this
      apply hpass γ hγ hzero
      intro u hu hitu
      obtain ⟨hu, hu'⟩ := hu
      have h1u := sub_nonneg.mpr hu'
      have hp : p u ∈ Icc (0:ℝ) 1 := by
        constructor
        · exact add_nonneg (mul_nonneg h1u hθ) (mul_nonneg hu hz.1)
        · unfold p
          linarith [mul_le_mul_of_nonneg_left hθ' h1u, mul_le_mul_of_nonneg_left hz.2 hu]
      rw [he] at hitu
      have h := hhit _ (hmix _ hp) hitu
      have hx : (mix (p u) l r).E cost ≤ max ((mix θ l r).E cost) ((mix z l r).E cost) := by
        let a := max ((mix θ l r).E cost) ((mix z l r).E cost)
        calc
          _ = (1-u) * (mix θ l r).E cost + u * (mix z l r).E cost := by
            simp only [E_mix, p]; ring
          _ ≤ (1-u)*a+u*a :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1u)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
          _ = a := by ring
      exact (max_lt hneg hn).not_ge (h.trans hx)
    have hn : l.E cost < 0 ∨ r.E cost < 0 := by
      by_contra! h
      exact hneg.not_ge (add_nonneg (mul_nonneg hθ h.1)
        (mul_nonneg (sub_nonneg.mpr hθ') h.2))
    rcases hn with hn|hn
    · have hu := follow 1 ⟨zero_le_one, le_rfl⟩ (by simpa [E_mix] using hn)
      exact hn.not_ge (il hl (by simpa [E] using hu))
    · have hu := follow 0 ⟨le_rfl, zero_le_one⟩ (by simpa [E_mix] using hn)
      exact hn.not_ge (ir hr (by simpa [E] using hu))

theorem cut_le {K : Sample α → Prop} (hK : Hereditary K)
    {safe hit : V → Prop} (hpass : Passage safe hit)
    {data : α → V} {f g : α → ℝ}
    (hleaf : ∀ i, K (atom i) → safe (data i) → f i ≤ g i)
    (hhit : ∀ s : Sample α, K s → hit (s.E data) → s.E f ≤ s.E g)
    {s : Sample α} (hs : K s) (hstart : safe (s.E data)) : s.E f ≤ s.E g := by
  rw [← sub_nonneg, ← E_sub]
  apply cut hK hpass _ _ hs hstart
  · exact fun i h ha => sub_nonneg.mpr (hleaf i h ha)
  · intro u h ha
    rw [E_sub]
    exact sub_nonneg.mpr (hhit u h ha)

end Sample
end Milton.P4
