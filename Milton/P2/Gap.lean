import Milton.P2.Expansion

/-!
A single scalar lower bound for the pair of power readings. The numerical
comparison uses only rational arithmetic and the fork inequality.
-/
noncomputable section
namespace Milton.P2
open Milton.Planar Milton.Transport Milton.Transport.Tree

theorem moments_le_one {T : Tree 2} (hT : T.Valid) {p r : Symbol 2}
    (hpr : ∀ n, (∑ i, n i ^ 2) = 1 → 0 ≤ p n ∧ 0 ≤ r n ∧ p n + r n ≤ 1) :
    T.mu p ≤ 1 ∧ T.mu r ≤ 1 ∧ T.K p r ≤ 1 := by
  have h₁ : T.mu (fun _ => 1) ≤ 1 := by
    rw [mu_const]
    nlinarith only [sq_nonneg (T.frac - 1/2)]
  refine ⟨le_trans (mu_mono hT ?_) h₁, le_trans (mu_mono hT ?_) h₁, ?_⟩
  · intro n hn
    obtain ⟨_,hr,hu⟩ := hpr n hn
    linarith
  · intro n hn
    obtain ⟨hp,_,hu⟩ := hpr n hn
    linarith
  calc
    T.K p r ≤ T.avg (fun i => T.tr p i * T.tr p i + T.tr r i * T.tr r i) := by
      apply avg_mono hT
      intro i
      unfold chi
      split <;> nlinarith only [sq_nonneg (T.tr p i - T.tr r i),
        sq_nonneg (T.tr p i), sq_nonneg (T.tr r i)]
    _ ≤ T.mu (fun _ => 1) := by
      rw [avg_add, avg_tr_mul_tr, avg_tr_mul_tr, ← mu_add]
      apply mu_mono hT
      intro n hn
      obtain ⟨hp,hr,hu⟩ := hpr n hn
      nlinarith only [mul_nonneg hp hr, mul_nonneg (add_nonneg hp hr)
        (sub_nonneg.mpr hu), hu]
    _ ≤ 1 := h₁

theorem numeric_gap (f P R K : ℝ) (hP : P ≤ 1) (hR : R ≤ 1) (hK : K ≤ 1)
    (hf : 1/225 ≤ 9 + 27*f + 175*P + 5175*R + 7500*K) :
    c₀ + 5/10^7*t^3 ≤
      cubic f P R K a b - 2*t^4*(b^2*P + a^2*R) -
      cubic f P R K (1/2) (-1/2) + k*f := by
  norm_num [cubic, c₀, k, a, b, t]
  linarith only [hP,hR,hK,hf]

theorem gap_of_fork (M : ℝ) (hM : 1 ≤ M) (T : Tree 2) (hT : T.Valid)
    (hf : 1/225 ≤ 9 + 27*T.frac + 175*T.mu (p M) + 5175*T.mu (r M) +
      7500*T.K (p M) (r M)) :
    c₀ + 5/10^7*t^3 ≤ treePower T (phase M) u - treePower T (phase M) v + k*T.frac := by
  obtain ⟨hP,hR,hK⟩ := moments_le_one hT (selectors hM)
  refine le_trans (numeric_gap _ _ _ _ hP hR hK hf) ?_
  exact add_le_add_left (sub_le_sub (coupled_expansion hM hT a b).1
    (coupled_expansion hM hT (1/2) (-1/2)).2) _

end Milton.P2
