import Milton.Common.TreeJumps
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Elementary facts about the ideal lamination model. They use the actual
fraction and load at every child. No choice of minimizing fields is needed.
-/
noncomputable section
namespace Milton.Transport
variable {d m : ℕ} {T : Tree d}

namespace Tree

theorem compatible_const (T : Tree d) (F : X d m) :
    T.Compatible F (fun _ => F) := by
  induction T with
  | leaf => rfl
  | node n θ l r ihl ihr =>
    rw [Compatible]
    refine ⟨0, ?_⟩
    have h0 : rankOne n (0 : Fin m → ℝ) = 0 := by
      funext j i
      simp [rankOne]
    simpa only [h0, smul_zero, add_zero, sub_zero] using And.intro ihl ihr

theorem Compatible.add {F G : X d m} {u v : T.Leaf → X d m}
    (hu : T.Compatible F u) (hv : T.Compatible G v) :
    T.Compatible (F + G) (fun i => u i + v i) := by
  induction T generalizing F G with
  | leaf b => simp only [Compatible] at *; rw [hu,hv]
  | node n θ l r ihl ihr =>
    rw [Compatible] at hu hv ⊢
    obtain ⟨a,hu₁,hu₂⟩ := hu
    obtain ⟨b,hv₁,hv₂⟩ := hv
    have hab : rankOne n (a + b) = rankOne n a + rankOne n b := by
      funext j i
      simp [rankOne, mul_add]
    refine ⟨a + b, ?_, ?_⟩
    · rw [hab, smul_add, add_add_add_comm]
      exact ihl hu₁ hv₁
    · rw [hab, smul_add, add_sub_add_comm]
      exact ihr hu₂ hv₂

theorem Compatible.smul {F : X d m} {u : T.Leaf → X d m}
    (hu : T.Compatible F u) (c : ℝ) :
    T.Compatible (c • F) (fun i => c • u i) := by
  induction T generalizing F with
  | leaf b => simp only [Compatible] at *; rw [hu]
  | node n θ l r ihl ihr =>
    rw [Compatible] at hu ⊢
    obtain ⟨a,hu₁,hu₂⟩ := hu
    have ha : rankOne n (c • a) = c • rankOne n a := by
      funext j i
      simp [rankOne, mul_left_comm]
    refine ⟨c • a, ?_, ?_⟩
    · rw [ha, smul_comm _ c, ← smul_add]
      exact ihl hu₁
    · rw [ha, smul_comm _ c, ← smul_sub]
      exact ihr hu₂

theorem Compatible.sub {F G : X d m} {u v : T.Leaf → X d m}
    (hu : T.Compatible F u) (hv : T.Compatible G v) :
    T.Compatible (F - G) (fun i => u i - v i) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem Compatible.avg_linear {F : X d m} {u : T.Leaf → X d m}
    (hu : T.Compatible F u) (φ : X d m →ₗ[ℝ] ℝ) :
    T.avg (fun i => φ (u i)) = φ F := by
  induction T generalizing F with
  | leaf => simp only [Compatible, avg] at *; rw [hu]
  | node n θ l r ihl ihr =>
    rw [Compatible] at hu
    obtain ⟨a,hu₁,hu₂⟩ := hu
    rw [avg, ihl hu₁, ihr hu₂]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    ring

end Tree

theorem treePower_le {L : Bool → X d m → ℝ} {F : X d m} (hT : T.Valid)
    (hL : ∀ b E, 0 ≤ L b E) {u : T.Leaf → X d m} (hu : T.Compatible F u) :
    treePower T L F ≤ T.avg (fun i => L (T.label i) (u i)) := by
  unfold treePower
  refine csInf_le ?_ ⟨u, hu, rfl⟩
  refine ⟨0, ?_⟩
  rintro y ⟨v,_,rfl⟩
  exact Tree.avg_nonneg hT (fun _ => hL _ _)

theorem le_treePower {L : Bool → X d m → ℝ} {F : X d m} {c : ℝ}
    (h : ∀ u : T.Leaf → X d m, T.Compatible F u →
      c ≤ T.avg (fun i => L (T.label i) (u i))) : c ≤ treePower T L F := by
  apply le_csInf
  · exact ⟨_,_,T.compatible_const F,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact h u hu

end Milton.Transport
