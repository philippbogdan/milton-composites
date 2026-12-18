import Milton.P9.PatchBars
import Milton.P9.TrialEstimate

/-!
# Exact additivity of the costs of separated corrections

The disjoint translates ensure that the square of the norm of a sum of
corrections is the sum of the squares at every point. Thus the recovery
bounds depend on the total bar volume, without any factor counting bars.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {B δ : ℝ} {c : Cell d} {K : Set (X d)} {q : ι → Bar d}

namespace BarFrame
variable (h : BarFrame R p B δ c K a q)
include h

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ι → X d → E}

theorem one_nonzero (hu : ∀ j, OnBar (q j) (u j)) (x : X d)
    {j k : ι} (hj : lift c.lattice a (u j) x ≠ 0) (hk : k ≠ j) :
    lift c.lattice a (u k) x = 0 := by
  by_contra he
  exact disjoint_left.mp (h.separate hk)
    (interior_subset ((hu k).inside (subset_tsupport _ he)))
    (interior_subset ((hu j).inside (subset_tsupport _ hj)))

theorem insertions_bound (hu : ∀ j, OnBar (q j) (u j)) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ j x, ‖u j x‖ ≤ A) (x : X d) : ‖insertions c.lattice a u x‖ ≤ A := by
  by_cases he : ∃ j, lift c.lattice a (u j) x ≠ 0
  · obtain ⟨j,hj⟩ := he
    rw [insertions,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun _ _ => h.one_nonzero hu x hj)]
    exact hb j _
  · push Not at he
    simpa only [insertions,he,Finset.sum_const_zero,norm_zero] using ha

theorem insertions_square (hu : ∀ j, OnBar (q j) (u j)) (x : X d) :
    ‖insertions c.lattice a u x‖^2 = ∑ j, ‖lift c.lattice a (u j) x‖^2 := by
  by_cases he : ∃ j, lift c.lattice a (u j) x ≠ 0
  · obtain ⟨j,hj⟩ := he
    rw [insertions,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun _ _ => h.one_nonzero hu x hj),Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    intro k _ hk
    simp [h.one_nonzero hu x hj hk]
  · push Not at he
    simp [insertions,he]

theorem insertions_cost (hu : ∀ j, OnBar (q j) (u j)) :
    (∫ x, ‖insertions c.lattice a u x‖^2 ∂c.avg) =
      (volume.real (openPeriod c.lattice))⁻¹ * ∑ j, ∫ x, ‖u j x‖^2 := by
  have hi (j : ι) (_ : j ∈ Finset.univ) :
      Integrable (fun x => ‖lift c.lattice a (u j) x‖^2) c.avg :=
    integrable_period_continuous _ ((lift_smooth (hu j).smooth
      ((hu j).shift (h.stay j))).continuous.norm.pow 2)
  simp_rw [h.insertions_square hu]
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : Function.support (fun x => ‖u j x‖^2) ⊆ shifted c.lattice a := by
    intro x hx
    apply (hu j).shift (h.stay j)
    exact subset_tsupport _ (fun h => hx (by simp [h]))
  exact lift_integral hs

theorem insertions_cauchy {u : ℕ → ι → X d → E}
    (hu : ∀ n j, OnBar (q j) (u n j))
    (hc : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖u n j x - u m j x‖^2) ≤ ε)
    (y : X d → E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖patched c.lattice a y (u n) x - patched c.lattice a y (u m) x‖^2 ∂c.avg) ≤ ε := by
  let V₀ := volume.real (openPeriod c.lattice)
  have hv : 0 < V₀ := measureReal_openPeriod_pos _
  let b := ε * V₀ / ((Fintype.card ι : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have ht (j) : ∀ᶠ N in atTop, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖u n j x - u m j x‖^2) ≤ b := by
    obtain ⟨N,hN⟩ := hc j b hb
    filter_upwards [eventually_ge_atTop N] with K hK n hn m hm
    exact hN n (hK.trans hn) m (hK.trans hm)
  obtain ⟨N,hN⟩ := (eventually_all.mpr ht).exists
  refine ⟨N,fun n hn m hm => ?_⟩
  simp_rw [patched_sub]
  rw [h.insertions_cost (u := fun j x => u n j x - u m j x)
    (fun j => (hu n j).sub (hu m j))]
  apply (inv_mul_le_iff₀ hv).mpr
  refine (Finset.sum_le_sum fun j _ => hN j n hn m hm).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ ((Fintype.card ι : ℝ)+1) * b :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = _ := by
      unfold b
      rw [mul_div_cancel₀ _ (by positivity),mul_comm]

end

theorem recovery_cost {H : V d} {y : Field d} {u : ι → Field d} {A : ℝ}
    (hy : Continuous y) (hk : ∀ x ∈ K, y x = H) (hb : ∀ x, ‖y x‖ ≤ B * ‖H‖)
    (hu : ∀ j, OnBar (q j) (u j)) (ha : 0 ≤ A)
    (he : ∀ j, (∫ x, ‖u j x‖^2) ≤ (q j).r^d * (A * ‖H‖^2)) :
    (∫ x, ‖patched c.lattice a y u x - H‖^2 ∂c.avg) ≤
      δ * (2 * ((B+1)^2 + A)) * ‖H‖^2 := by
  have hv := measureReal_openPeriod_pos c.lattice
  have hs : (∫ x, ‖insertions c.lattice a u x‖^2 ∂c.avg) ≤ δ * (A * ‖H‖^2) := by
    rw [h.insertions_cost hu]
    apply (inv_mul_le_iff₀ hv).mpr
    refine (Finset.sum_le_sum fun j _ => he j).trans ?_
    rw [← Finset.sum_mul,← mul_assoc (volume.real _) δ, mul_comm _ δ]
    exact mul_le_mul_of_nonneg_right h.small (mul_nonneg ha (sq_nonneg _))
  have hi : Integrable (fun x => ‖y x - H‖^2) c.avg :=
    integrable_period_continuous _ ((hy.sub continuous_const).norm.pow 2)
  have ht : (∫ x, ‖y x - H‖^2 ∂c.avg) ≤ δ * ((B+1)^2 * ‖H‖^2) := by
    apply cost_outside h.openK.measurableSet h.large
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
    · intro x hx
      simp [hk x hx]
    · filter_upwards with x
      rw [← mul_pow,add_mul,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)) _
  have hi' : Integrable (fun x => ‖insertions c.lattice a u x‖^2) c.avg :=
    integrable_period_continuous _ ((show Continuous (insertions c.lattice a u) from
      continuous_finsetSum _ (fun j _ => (lift_smooth (hu j).smooth
        ((hu j).shift (h.stay j))).continuous)).norm.pow 2)
  calc
    _ ≤ ∫ x, 2 * (‖y x - H‖^2 + ‖insertions c.lattice a u x‖^2) ∂c.avg := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hi.add hi').const_mul _) (Eventually.of_forall fun x => ?_)
      change ‖y x + insertions c.lattice a u x - H‖^2 ≤
        2 * (‖y x - H‖^2 + ‖insertions c.lattice a u x‖^2)
      rw [← sub_add_eq_add_sub]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖y x - H‖ - ‖insertions c.lattice a u x‖)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hi']
      refine (mul_le_mul_of_nonneg_left (add_le_add ht hs) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      ring

end BarFrame
end Milton.P9
