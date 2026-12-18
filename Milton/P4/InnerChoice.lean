import Milton.P4.Selections
import Milton.P4.Ordered

/-! Local selections where the smallest entry may change sign.
Keep a negative entry with probability one. The two transverse
entries need only small probabilities. If all three choices cannot
be disjoint then the determinant scale is quadratically small. -/
noncomputable section
namespace Milton.P4.Patch
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Choice

variable {g s κ c η q : ℝ}

theorem small_error (hk : 0 < κ) (hk' : κ ≤ 1/16) (he' : η ≤ κ^4) : η ≤ κ/4 := by
  have h3 : κ^3 ≤ (1/16:ℝ)^3 := pow_le_pow_left₀ hk.le hk' _
  rw [show κ^4 = κ^3*κ by ring] at he'
  linarith only [he',mul_le_mul_of_nonneg_right h3 hk.le,hk]

theorem small_q (hk : 0 < κ) (hk' : κ ≤ 1/16) (hc : 0 < c)
    (he : 0 ≤ η) (he' : η ≤ κ^4) (hq : 0 < q)
    (hs : s ≤ 4*q) (hg : κ*s + c*q^2 - η ≤ g)
    (hm : (1-4*κ)*g ≤ κ*s) : q ≤ (1+34/c)*κ^2 := by
  have hhalf : 1/2 ≤ 1-4*κ := by linarith only [hk']
  have h₀ := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-4*κ by linarith only [hhalf])
  have h₁ := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hc.le (sq_nonneg q))
  have h₂ := mul_le_mul_of_nonneg_left hs (sq_nonneg κ)
  have h₃ : c*q^2 ≤ 32*κ^2*q + 2*η := by
    linarith only [h₀,h₁,h₂,hm,mul_nonneg hk.le he]
  rw [add_mul, one_mul]
  rcases le_or_gt q (κ^2) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine (show q ≤ 34/c * κ^2 from ?_).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hq
  linarith only [h₃,he',mul_le_mul_of_nonneg_left h.le (sq_nonneg κ)]

theorem first_share (hk : 0 < κ) (hc : 0 < c) (he : 0 ≤ η)
    (hn : q ≤ 0 → 4*q ≤ s ∧ s ≤ q/4 ∧ |g-κ*s| ≤ η)
    (hp : 0 < q → q/8 ≤ s ∧ s ≤ 4*q ∧ κ*s + c*q^2 - η ≤ g) :
    ∃ p ∈ Set.Icc (0:ℝ) 1,
      (g < 0 → p = 1) ∧ |p*g-κ*s| ≤ η ∧
      (q ≤ 0 → p = 1) ∧ (0 < q → p*g ≤ κ*s) := by
  rcases le_or_gt q 0 with h|h
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,fun _ => rfl,?_,fun _ => rfl,fun h' => (h.not_gt h').elim⟩
    simpa only [one_mul] using (hn h).2.2
  rcases le_or_gt g (κ*s) with hw|hw
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,fun _ => rfl,?_,fun _ => rfl,fun _ => by simpa using hw⟩
    rw [one_mul, abs_le]
    constructor <;> linarith only [he,hw,(hp h).2.2,mul_nonneg hc.le (sq_nonneg q)]
  have hx : 0 < κ*s := mul_pos hk (lt_of_lt_of_le (by positivity) (hp h).1)
  have hg := hx.trans hw
  refine ⟨κ*s/g,⟨(div_pos hx hg).le,(div_le_one hg).mpr hw.le⟩,
    fun h' => (h'.not_ge hg.le).elim, ?_,fun h' => (h.not_ge h').elim, ?_⟩
  · simpa only [div_mul_cancel₀ _ hg.ne',sub_self,abs_zero] using he
  · exact fun _ => (div_mul_cancel₀ _ hg.ne').le

theorem transverse_share (hk : 0 < κ) (hg : g ∈ Set.Icc (3/2:ℝ) 2)
    (hs : s ∈ Set.Icc (1/2:ℝ) 2) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 2*κ ∧ p*g = κ*s := by
  have h₀ : 0 < g := by linarith [hg.1]
  have h₁ : 0 < s := by linarith [hs.1]
  refine ⟨κ*s/g,by positivity,(div_le_iff₀ h₀).mpr ?_, div_mul_cancel₀ _ h₀.ne'⟩
  have h : s ≤ 2*g := by linarith [hg.1,hs.2]
  linarith only [mul_le_mul_of_nonneg_left h hk.le]

private theorem entry_bounds (hq : |q| ≤ 1/16)
    (hn : q ≤ 0 → 4*q ≤ s ∧ s ≤ q/4 ∧ |g-κ*s| ≤ η)
    (hp : 0 < q → q/8 ≤ s ∧ s ≤ 4*q ∧ κ*s + c*q^2 - η ≤ g) :
    -(1/4:ℝ) ≤ s ∧ s ≤ 1/4 := by
  rcases le_or_gt q 0 with h|h
  · constructor <;> linarith only [(hn h).1,(hn h).2.1,h,(abs_le.mp hq).1]
  · constructor <;> linarith only [(hp h).1,(hp h).2.1,h,(abs_le.mp hq).2]

theorem trace_bounds {u S : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/16)
    (he' : η ≤ κ^4) (hq : |q| ≤ 1/16)
    (hn : q ≤ 0 → 4*q ≤ s ∧ s ≤ q/4 ∧ |g-κ*s| ≤ η)
    (hp : 0 < q → q/8 ≤ s ∧ s ≤ 4*q ∧ κ*s + c*q^2 - η ≤ g)
    (hu : |u - κ*s| ≤ η) (hS : 1 ≤ S ∧ S ≤ 4) :
    κ/2 ≤ u + κ*S ∧ u + κ*S ≤ 1/2 := by
  obtain ⟨hs,hs'⟩ := entry_bounds hq hn hp
  have he := small_error hk hk' he'
  constructor
  · linarith only [he,(abs_le.mp hu).1,mul_le_mul_of_nonneg_left hs hk.le,
      mul_le_mul_of_nonneg_left hS.1 hk.le]
  · linarith only [he,(abs_le.mp hu).2,mul_le_mul_of_nonneg_left hs' hk.le,
      mul_le_mul_of_nonneg_left hS.2 hk.le,hk']

theorem neg_area {u S : ℝ} (hk : 0 < κ) (he : 0 ≤ η) (hq : q ≤ 0)
    (hs : s ≤ q/4) (hu : |u - κ*s| ≤ η) (hS : 1 ≤ S ∧ S ≤ 4) :
    u * (κ*S) ≤ κ^2*q/4 + 4*κ*η := by
  have hS₀ : 0 ≤ S := by linarith [hS.1]
  have hup : u ≤ κ*q/4 + η := by
    linarith only [(abs_le.mp hu).2,mul_le_mul_of_nonneg_left hs hk.le]
  linarith only [mul_le_mul_of_nonneg_right hup (mul_nonneg hk.le hS₀),
    mul_le_mul_of_nonpos_left hS.1 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) hq),
    mul_le_mul_of_nonneg_left hS.2 (mul_nonneg hk.le he)]

theorem pos_area {u S : ℝ} (hk : 0 < κ) (_hc : 0 < c) (hq : 0 < q)
    (hs : s ≤ 4*q) (hu : u ≤ κ*s) (hS : 1 ≤ S ∧ S ≤ 4)
    (ht : q ≤ (1+34/c)*κ^2) :
    u * (κ*S) ≤ 16 * (1+34/c) * κ^4 := by
  have hS₀ : 0 ≤ S := by linarith [hS.1]
  have hu' : u ≤ 4*κ*q := by linarith only [hu,mul_le_mul_of_nonneg_left hs hk.le]
  have ha := mul_le_mul hu' (mul_le_mul_of_nonneg_left hS.2 hk.le)
    (mul_nonneg hk.le hS₀) (by positivity)
  linarith only [ha,mul_le_mul_of_nonneg_left ht (sq_nonneg κ)]

end Choice

open Choice

theorem inner_choice {d : Fin 3 → Vec} {g : Vec} {α κ c η q : ℝ}
    (hd : Frame d) (hc : 0 < c) (hk : 0 < κ) (hk' : κ ≤ 1/16)
    (he : 0 ≤ η) (he' : η ≤ κ^4) (hq : |q| ≤ 1/16)
    (hg : ∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2)
    (hs : ∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2)
    (hnegq : q ≤ 0 → 4*q ≤ stresses α g 0 ∧ stresses α g 0 ≤ q/4 ∧
      |g 0 - κ * stresses α g 0| ≤ η)
    (hposq : 0 < q → q/8 ≤ stresses α g 0 ∧ stresses α g 0 ≤ 4*q ∧
      κ * stresses α g 0 + c*q^2 - η ≤ g 0) :
    ∃ s : Sample Mat, Mixture (spectral d g) s ∧
      ‖s.E id - κ • stress α (spectral d g)‖ ≤ η ∧
      κ/2 ≤ (s.E id).trace ∧ (s.E id).trace ≤ 1/2 ∧
      s.E area ≤ 16 * (1+34/c) * κ^4 ∧
      (q ≤ 0 → s.E area ≤ κ^2*q/4 + 4*κ*η) := by
  let S := stresses α g
  obtain ⟨p₀,hp₀,hneg,herr,hn,hp⟩ := first_share hk hc he hnegq hposq
  obtain ⟨p₁,hp₁,hs₁,hg₁⟩ := transverse_share hk (hg 1 (by decide)) (hs 1 (by decide))
  obtain ⟨p₂,hp₂,hs₂,hg₂⟩ := transverse_share hk (hg 2 (by decide)) (hs 2 (by decide))
  let p : Vec := ![p₀,p₁,p₂]
  let u : Vec := fun i => p i * g i
  have h1 : u 1 = κ*S 1 := hg₁
  have h2 : u 2 = κ*S 2 := hg₂
  have h0 : |u 0 - κ*S 0| ≤ η := herr
  have hh1 := hs 1 (by decide)
  have hh2 := hs 2 (by decide)
  have hS : 1 ≤ S 1 + S 2 ∧ S 1 + S 2 ≤ 4 := by
    unfold S
    constructor <;> linarith only [hh1.1,hh1.2,hh2.1,hh2.2]
  have htrace := trace_bounds hk hk' he' hq hnegq hposq h0 hS
  have hshare (i) : p i ∈ Set.Icc (0:ℝ) 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact hp₀
    · exact ⟨hp₁.le,hs₁.trans (by linarith only [hk'])⟩
    · exact ⟨hp₂.le,hs₂.trans (by linarith only [hk'])⟩
  have hcap : p 1 + p 2 ≤ 1 := by
    change p₁+p₂ ≤ 1
    linarith only [hs₁,hs₂,hk']
  have hsign (i : Fin 3) (hi : g i < 0) : p i = 1 := by
    by_cases hi' : i = 0
    · subst i
      exact hneg hi
    exfalso
    linarith only [hi,(hg i hi').1]
  have hcost : 0 ≤ 16 * (1+34/c) * κ^4 := by positivity
  have hselect : ∃ s : Sample Mat, Mixture (spectral d g) s ∧ s.E id = spectral d u ∧
      s.E area ≤ 16 * (1+34/c) * κ^4 ∧
      (q ≤ 0 → s.E area ≤ κ^2*q/4 + 4*κ*η) := by
    by_cases hall : ∑ i, p i ≤ 1
    · rw [Fin.sum_univ_three] at hall
      change p₀+p₁+p₂ ≤ 1 at hall
      have h₀ : p₀ ≠ 1 := by intro hx; linarith only [hall,hp₁,hp₂,hx]
      have hpos (i : Fin 3) : 0 ≤ g i := by
        by_cases hi : i = 0
        · subst i
          exact le_of_not_gt fun h => h₀ (hneg h)
        linarith only [(hg i hi).1]
      obtain ⟨s,hm,hu,ha⟩ := singles hd hpos hshare (by rw [Fin.sum_univ_three]; exact hall)
      exact ⟨s,hm,hu,ha.trans_le hcost,fun h => (h₀ (hn h)).elim⟩
    obtain ⟨s,hm,hu,ha⟩ := independent hd hsign hshare hcap
    change s.E area = u 0 * (u 1 + u 2) at ha
    rw [h1,h2,← mul_add] at ha
    refine ⟨s,hm,hu,?_⟩
    rw [ha]
    have hn' (h : q ≤ 0) : u 0 * (κ*(S 1+S 2)) ≤ κ^2*q/4 + 4*κ*η :=
      neg_area hk he h (hnegq h).2.1 h0 hS
    refine ⟨?_,hn'⟩
    rcases le_or_gt q 0 with h|h
    · apply (hn' h).trans
      have hb : 4*κ*η ≤ κ^4 := by
        exact (mul_le_of_le_one_left he (by linarith only [hk'])).trans he'
      have ht : 1 ≤ 16 * (1+34/c) := by linarith only [show 0 < 34/c by positivity]
      linarith only [hb, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) h,
        mul_le_mul_of_nonneg_right ht (show 0 ≤ κ^4 by positivity)]
    · rw [Fin.sum_univ_three] at hall
      change ¬p₀+p₁+p₂ ≤ 1 at hall
      have hμ : (1-4*κ)*g 0 ≤ κ*S 0 := by
        rcases le_or_gt 0 (g 0) with h'|h'
        · have h₀ : 1-4*κ ≤ p₀ := by linarith only [hall,hs₁,hs₂]
          exact (mul_le_mul_of_nonneg_right h₀ h').trans (hp h)
        · have ht : 0 < S 0 := (by positivity : 0 < q/8).trans_le (hposq h).1
          exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hk']) h'.le).trans
            (mul_pos hk ht).le
      have ht := small_q hk hk' hc he he' h (hposq h).2.1 (hposq h).2.2 hμ
      exact pos_area hk hc h (hposq h).2.1 (hp h) hS ht
  obtain ⟨s,hm,hu,harea⟩ := hselect
  have heq : (s.E id).trace = u 0 + κ * (S 1+S 2) := by
    rw [hu,spectral_trace hd,Fin.sum_univ_three,h1,h2,mul_add,add_assoc]
  refine ⟨s,hm,?_,?_,?_,harea⟩
  · rw [hu,stress_spectral hd,← spectral_smul,← spectral_sub]
    apply le_of_sq_le_sq _ he
    rw [norm_spectral hd, Fin.sum_univ_three]
    change (u 0 - κ*S 0)^2 + (u 1 - κ*S 1)^2 + (u 2 - κ*S 2)^2 ≤ η^2
    rw [h1,h2,sub_self,sub_self]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h0 2
  · rw [heq]; exact htrace.1
  · rw [heq]
    exact htrace.2

end Milton.P4.Patch
