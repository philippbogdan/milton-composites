import Milton.P5.Moments
import Milton.P5.PD
import Milton.Common.Fork

/-!
Attach the fraction and directional moments to each finite tree. The
same data must account for every test. The fourth-order remainder is
independent of the depth, the shares and the layer normals.
-/
noncomputable section
namespace Milton.P5
open Milton.Transport

abbrev Law := Test → ℝ

def Fits (D : Moments) (L : Law) : Prop :=
  ∀ {s t : ℝ} {v e : V} (hs : 0 < s) (hs' : s < 1/2) (ht : 0 < t),
    t < 1/8 → v 0 ^ 2 + v 1 ^ 2 ≤ 2 → v 0*e 0 + v 1*e 1 = 1 →
    |L (reading hs hs' ht v e) - shear s e - t * frac D +
      t^2 * μ D (signal s v) - t^3 * K D (signal s v) (signal s v)| ≤ 128*t^4

def treeData (T : Transport.Tree 2) : Moments :=
  (T.frac, fun a => T.mu (extend a), fun a b => T.K (extend a) (extend b))

variable {T : Transport.Tree 2}

theorem tree_regular (h : T.Valid) : Regular (treeData T) := by
  constructor
  · exact (Tree.frac_mem h).1
  · exact (Tree.frac_mem h).2
  · change T.mu (extend 1) ≤ 1
    apply le_trans (Tree.mu_mono h (r := fun _ => 1) ?_)
    · rw [Tree.mu_const]
      nlinarith only [sq_nonneg (T.frac - 1/2)]
    · intro n hn
      rw [extend_unit _ _ hn]
      exact le_rfl
  · intro a b he
    apply Tree.mu_mono h
    intro n hn
    rw [extend_unit _ _ hn, extend_unit _ _ hn]
    exact he _
  · intro a b
    exact (congrArg T.mu (extend_add a b)).trans (T.mu_add _ _)
  · intro c a
    exact (congrArg T.mu (extend_smul c a)).trans (T.mu_smul _ _)
  · intro a b
    exact T.K_comm _ _
  · intro a b c
    change T.K (extend (a+b)) _ = _
    rw [extend_add, Tree.K_add]
    rfl
  · intro c a b
    change T.K (extend (c • a)) _ = _
    rw [extend_smul, Tree.K_smul]
    rfl
  · intro a
    change 0 ≤ T.K (extend a) (extend a)
    apply Tree.avg_nonneg h
    intro i
    rw [mul_assoc]
    exact mul_nonneg (by unfold Tree.chi; split <;> simp) (mul_self_nonneg _)
  · intro a
    change T.K (extend a) (extend a) ≤ T.mu (extend (a*a))
    rw [extend_mul, ← Tree.avg_tr_mul_tr]
    apply Tree.avg_mono h
    intro i
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_self_nonneg _) (by unfold Tree.chi; split <;> simp)

theorem tree_obstruct (h : T.Valid) : Obstruct (treeData T) := by
  intro p r hp
  apply Tree.fork h
  intro n hn
  rw [extend_unit _ _ hn, extend_unit _ _ hn]
  exact hp _

theorem tr_congr (h : T.Valid) {a b : V → ℝ}
    (he : ∀ n, (∑ i, n i ^ 2) = 1 → a n = b n) : T.tr a = T.tr b := by
  induction T with
  | leaf => rfl
  | node n θ l r il ir =>
    rcases h with ⟨hn,_,_,hl,hr⟩
    funext i
    cases i <;> simp only [Tree.tr, Sum.elim_inl, Sum.elim_inr, il hl, ir hr, he n hn]

theorem tree_fits (h : T.Valid) : Fits (treeData T) (treeLaw T) := by
  intro s t v e hs hs' ht ht' hv he
  have heq : T.tr (extend (signal s v)) = T.tr (m s v) := by
    apply tr_congr h
    intro n hn
    rw [extend_unit _ _ hn]
    exact signal_apply (by linarith) (by linarith) _ _
  have H := tree_expansion h hs hs' ht ht' hv he
  simp only [treeLaw, reading, frac, μ, K, treeData, Tree.mu, Tree.K, heq]
  exact H

end Milton.P5
