import Milton.P8.Perturb
import Milton.P8.Subpatch

/-! A continuous transition of N copies between two prescribed templates.
At most one box is away from the endpoints at a given control. This
bounds the loss of volume even when the two subcubes are both small. -/

noncomputable section
namespace Milton.P8.Tune
open Filter Topology

variable {d N : ℕ} {η v : ℝ}

/-- Fraction of the side assigned to the positive corner of box k. -/
def slider (η : ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  max η (min (1-η) (N * ((1+x)/2) - (k.val : ℝ)))

theorem continuous_slider (η : ℝ) (k : Fin N) : Continuous (slider η k) := by
  unfold slider
  fun_prop

theorem slider_pos (hη : 0 < η) (k : Fin N) (x : ℝ) : 0 < slider η k x :=
  hη.trans_le (le_max_left _ _)

theorem slider_lt (hη : 0 < η) (hu : η ≤ 1/2) (k : Fin N) (x : ℝ) :
    slider η k x < 1 := by
  exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))

theorem slider_lo (hη : 0 < η) (k : Fin N) (x : ℝ)
    (h : (N:ℝ) * ((1+x)/2) ≤ k.val) : slider η k x = η := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem slider_hi (hη : 0 < η) (hu : η ≤ 1/2) (k : Fin N) (x : ℝ)
    (h : (k.val:ℝ) + 1 ≤ N * ((1+x)/2)) : slider η k x = 1-η := by
  rw [slider, min_eq_left (by linarith),max_eq_right (by linarith)]

theorem slider_neg_one (hη : 0 < η) (k : Fin N) : slider η k (-1) = η :=
  slider_lo hη _ _ (by simp)

theorem slider_one (hη : 0 < η) (hu : η ≤ 1/2) (k : Fin N) :
    slider η k 1 = 1-η := by
  have hh : (k.val:ℝ)+1 ≤ N := by exact_mod_cast k.isLt
  exact slider_hi hη hu _ _ (by linarith)

private theorem sum_except_one {ι : Type} [Fintype ι] {f : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ i j, f i < a → f j < a → i = j) :
    (Fintype.card ι : ℝ) * a ≤ (∑ i, f i) + a := by
  classical
  by_cases he : ∃ i, f i < a
  · obtain ⟨j,hj⟩ := he
    have h : ∑ _ : ι, a ≤ ∑ i, (f i + if i = j then a else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact le_add_of_nonneg_left (hf _)
      · rw [ite_eq_right hij, add_zero]
        exact not_lt.mp fun h => hij (hu i j h hj)
    simpa [Finset.sum_add_distrib,nsmul_eq_mul] using h
  · have h : ∑ _ : ι, a ≤ ∑ i, f i :=
      Finset.sum_le_sum fun i _ => not_lt.mp fun hi => he ⟨i,hi⟩
    simpa [nsmul_eq_mul] using h.trans (le_add_of_nonneg_right ha)

def covered (d : ℕ) (η : ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  (1 - slider η k x)^d + slider η k x ^ d

theorem coverage (d : ℕ) (N : ℕ) (hη : 0 < η) (hu : η ≤ 1/2) (x : ℝ) :
    (N:ℝ) * (1-η)^d ≤ (∑ k : Fin N, covered d η k x) + (1-η)^d := by
  have hp : 0 ≤ (1-η)^d := pow_nonneg (by linarith) _
  have ha (k : Fin N) := pow_nonneg (slider_pos hη k x).le d
  have hb (k : Fin N) := pow_nonneg (sub_nonneg.mpr (slider_lt hη hu k x).le) d
  have h (k : Fin N) (hk : covered d η k x < (1-η)^d) :
      (k.val:ℝ) < N * ((1+x)/2) ∧ (N:ℝ) * ((1+x)/2) < k.val + 1 := by
    constructor
    · by_contra! he
      have hh := ha k
      rw [covered, slider_lo hη k x he] at hk
      rw [slider_lo hη k x he] at hh
      linarith
    · by_contra! he
      have hh := hb k
      rw [covered, slider_hi hη hu k x he] at hk
      rw [slider_hi hη hu k x he] at hh
      linarith
  conv_lhs => rw [← Fintype.card_fin N]
  apply sum_except_one hp (fun k => add_nonneg (hb k) (ha k))
  intro i j hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hh : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    linarith only [(h i hi).2,(h j hj).1,hh]
  · exact heq
  · have hh : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
    linarith only [(h j hj).2,(h i hi).1,hh]

theorem choose_width (hd : 0 < d) (hv : 0 < v) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 1-v < (1-η)^d ∧ η^d < v := by
  have h : Continuous (fun x : ℝ => (1-x)^d) := by fun_prop
  have h' : Continuous (fun x : ℝ => x^d) := by fun_prop
  have h0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1/2 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, 1-v < (1-η)^d :=
    ((h.tendsto 0).eventually_const_lt (by simp [hv])).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, η^d < v :=
    ((h'.tendsto 0).eventually_lt_const (by simpa [zero_pow hd.ne'] using hv)).filter_mono
      nhdsWithin_le_nhds
  exact (h0.and (h1.and (h2.and h3))).exists

end Milton.P8.Tune
