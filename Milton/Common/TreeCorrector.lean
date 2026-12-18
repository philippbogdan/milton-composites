import Milton.Common.TreeTrial
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
A vector-valued transform of the phase jumps solves the first variation
equations at the reference phase. This argument also handles repeated
normals in unrelated subtrees.
-/
noncomputable section
namespace Milton.Transport.Tree

variable {d m : ℕ} {T : Tree d}

abbrev Form (d m : ℕ) := X d m →ₗ[ℝ] X d m →ₗ[ℝ] ℝ

def corrector : (T : Tree d) → ((Fin d → ℝ) → X d m) → T.Leaf → X d m
  | leaf _, _, _ => 0
  | node n θ l r, N, i =>
    Sum.elim
      (fun j => l.corrector N j + (l.frac - (node n θ l r).frac) • N n)
      (fun j => r.corrector N j + (r.frac - (node n θ l r).frac) • N n) i

theorem corrector_linear (T : Tree d) (N : (Fin d → ℝ) → X d m)
    (φ : X d m →ₗ[ℝ] ℝ) (i : T.Leaf) :
    φ (T.corrector N i) = T.tr (fun n => φ (N n)) i := by
  induction T with
  | leaf => simp [corrector, tr]
  | node n θ l r il ir =>
    cases i <;> simp only [corrector, tr, Sum.elim_inl, Sum.elim_inr, map_add,
      map_smul, smul_eq_mul, il, ir]

theorem corrector_apply (T : Tree d) (N : (Fin d → ℝ) → X d m)
    (i : T.Leaf) (j : Fin m) (l : Fin d) :
    T.corrector N i j l = T.tr (fun n => N n j l) i := by
  induction T with
  | leaf => rfl
  | node n θ l r il ir =>
    cases i <;> simp only [corrector, tr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, il, ir]

theorem compatible_corrector (hT : T.Valid) {N : (Fin d → ℝ) → X d m}
    (hN : ∀ n : Fin d → ℝ, (∑ i, n i ^ 2) = 1 → ∃ a, N n = rankOne n a) :
    T.Compatible 0 (T.corrector N) := by
  induction T with
  | leaf => rfl
  | node n θ l r il ir =>
    obtain ⟨hn,_,_,hl,hr⟩ := hT
    obtain ⟨a,ha⟩ := hN n hn
    have hx : (l.frac - (node n θ l r).frac) • N n =
        (1 - θ) • rankOne n ((l.frac - r.frac) • a) := by
      rw [ha]
      funext j i
      simp only [rankOne, Pi.smul_apply, smul_eq_mul, frac]
      ring
    have hy : (r.frac - (node n θ l r).frac) • N n =
        -(θ • rankOne n ((l.frac - r.frac) • a)) := by
      rw [ha]
      funext j i
      simp only [rankOne, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, frac]
      ring
    rw [Compatible]
    refine ⟨(l.frac - r.frac) • a, ?_, ?_⟩
    · rw [← hx]
      exact (il hl).add (l.compatible_const _)
    · rw [sub_eq_add_neg, ← hy]
      exact (ir hr).add (r.compatible_const _)

theorem corrector_stationary (hT : T.Valid) (A : Form d m)
    (B : X d m →ₗ[ℝ] ℝ) {N : (Fin d → ℝ) → X d m}
    (hN : ∀ n : Fin d → ℝ, (∑ i, n i ^ 2) = 1 → ∀ a,
      A (N n) (rankOne n a) = B (rankOne n a))
    {F : X d m} {u : T.Leaf → X d m} (hu : T.Compatible F u) :
    T.avg (fun i => A (T.corrector N i) (u i)) =
      T.avg (fun i => T.chi i * B (u i)) - T.frac * B F := by
  induction T generalizing F with
  | leaf b =>
    rw [Compatible] at hu
    cases b <;> simp [avg, corrector, chi, label, frac, hu]
  | node n θ l r il ir =>
    obtain ⟨hn,_,_,hl,hr⟩ := hT
    obtain ⟨a,hu₁,hu₂⟩ := hu
    rw [avg, avg]
    simp only [corrector, Sum.elim_inl, Sum.elim_inr, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [l.avg_add, r.avg_add, l.avg_smul, r.avg_smul, il hl hu₁, ir hr hu₂,
      hu₁.avg_linear, hu₂.avg_linear]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hN n hn, frac, chi_inl, chi_inr]
    ring!

end Milton.Transport.Tree
