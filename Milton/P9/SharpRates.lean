import Milton.Companion.P9.Sharp
import Milton.P9.Corner
import Milton.P10.Supremum
import Milton.Targets.P9

/-! Reduction of the unrestricted dimensional statement to exact positive
isotropic responses. Their volume fractions are forced to tend to one. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Porous Milton.P8 Filter
open scoped Topology
variable {d : ℕ} {D : Tensor d} {κ μ : ℝ}

theorem corner_of_exact (hd : 2 ≤ d) (hi : isotropic D κ μ)
    (hk : 0 < κ) (hm : 0 < μ) {c : ℕ → Cell d}
    (h : ∀ n, response (c n) .void D (target d κ μ (loss n))) :
    corner D μ c (fun n => loss n * κ) (fun n => (1-loss n) * μ) := by
  have hp (n) : pair (c n) D (loss n * κ) ((1-loss n) * μ) :=
    ⟨_,h n,iso_isotropic _ _ _⟩
  have hf (n) : 1-loss n ≤ (c n).frac :=
    le_of_mul_le_mul_right (shear_affine hd hi (hp n)) hm
  refine ⟨fun n => ?_,?_,?_,?_⟩
  · refine ⟨by linarith only [hf n,loss_half n],?_,hp n,mul_pos (loss_pos n) hk,
      mul_pos (by linarith [loss_half n]) hm,
      mul_lt_of_lt_one_left hm (sub_lt_self _ (loss_pos n))⟩
    refine (frac_le_one _).lt_of_ne fun he => ?_
    have hx := bulk_full (by omega) (hi.pd hk hm) hi (hp n) he
    exact (mul_lt_of_lt_one_left hk (by linarith [loss_half n] : loss n < 1)).ne hx
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds hf
      (fun n => frac_le_one (c n))
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub loss_lim
  · simpa using loss_lim.mul_const κ
  · simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub loss_lim).mul_const μ

private theorem rate_le {a C : ℝ} (ha : 0 ≤ a) (hac : a ≤ C)
    {n : ℕ} (hn : 1 ≤ n) : loss n * a ≤ C / n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [loss,div_mul_eq_mul_div,one_mul]
  exact (div_le_div_of_nonneg_left ha hn' (by linarith)).trans
    (div_le_div_of_nonneg_right hac hn'.le)

theorem sharp_of_responses
    (h : ∀ d : ℕ, 2 ≤ d → ∀ κ μ : ℝ, 0 < κ → 0 < μ →
      ∀ D : Tensor d, pd D → isotropic D κ μ →
      ∀ n : ℕ, ∃ c : Cell d, response c .void D (target d κ μ (loss n))) :
    Sharp := by
  intro d hd κ μ hk hm D hD hi
  choose c hc using h d hd κ μ hk hm D hD hi
  have hcor := corner_of_exact hd hi hk hm hc
  refine ⟨c,_,_,max κ μ,1,hcor,hk.trans_le (le_max_left _ _),one_pos,?_,?_⟩
  · intro n hn
    rw [show μ - (1-loss n)*μ = loss n * μ by ring]
    exact ⟨mul_pos (loss_pos n) hk,rate_le hk.le (le_max_left _ _) hn,
      mul_pos (loss_pos n) hm,rate_le hm.le (le_max_right _ _) hn⟩
  · intro p hp
    exact ⟨P10.sharp_of_corner hd hi hk hm hp hcor,
      fun _ _ _ hs => penalty_lt hd hk hm hD hi hs hp,penalty_tendsto hcor _⟩

theorem Sharp.answer9 (h : Sharp) : Answer := by
  intro d hd κ μ hk hm
  let D := iso d κ μ
  have hi : isotropic D κ μ := iso_isotropic _ _ _
  obtain ⟨c,K,M,_,_,hcor,_⟩ := h d (by omega) κ μ hk hm D (hi.pd hk hm) hi
  exact ⟨D,hi.pd hk hm,hi,c,K,M,hcor⟩

theorem answer10_of_answer9 (h : Answer) : P10.Answer := by
  intro d hd κ μ hk hm
  obtain ⟨D,hD,hi,c,K,M,hcor⟩ := h _ hd _ _ hk hm
  exact ⟨fun _ hD' hi' _ _ _ hs _ hp => penalty_lt (by omega) hk hm hD' hi' hs hp,
    D,hD,hi,c,K,M,hcor,fun p _ => penalty_tendsto hcor p⟩

end Milton.P9
