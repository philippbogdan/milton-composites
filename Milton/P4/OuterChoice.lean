import Milton.P4.Weyl
import Milton.P4.Selections

/-! Outside the central region each of three diagonal choices can be
made separately. Their probabilities sum to at most one. -/
noncomputable section
namespace Milton.P4.Patch
open Matrix
open scoped Matrix.Norms.Frobenius

theorem outer_choice {A : Mat} {κ α d C : ℝ}
    (ha : A.IsSymm) (hd : 0 < d) (_hC : 1 ≤ C)
    (hlo : Lower A d) (hlo' : Lower (stress α A) d) (hhi : ‖stress α A‖ ≤ C)
    (hk : 0 < κ) (hk' : 3*κ*C ≤ d) (hk'' : 3*κ*C ≤ 1/2) :
    ∃ s : Sample Mat, Mixture A s ∧ s.E id = κ • stress α A ∧
      3*κ*d ≤ (s.E id).trace ∧ (s.E id).trace ≤ 1/2 ∧ s.E area = 0 := by
  obtain ⟨e,hf,g,_,rfl⟩ := ordered ha
  rw [lower_spectral hf] at hlo
  rw [stress_spectral hf, lower_spectral hf] at hlo'
  rw [stress_spectral hf] at hhi
  let h := stresses α g
  have hb (i : Fin 3) : h i ≤ C := by
    have hx : h i ^ 2 ≤ ‖spectral e h‖^2 := by
      rw [norm_spectral hf]
      exact Finset.single_le_sum (f := fun i => h i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact (le_of_sq_le_sq hx (norm_nonneg _)).trans hhi
  let p := fun i => κ * h i / g i
  have hp (i : Fin 3) : p i ∈ Set.Icc (0:ℝ) (1/3) := by
    have hi := hd.trans_le (hlo i)
    refine ⟨div_nonneg (mul_nonneg hk.le (hd.le.trans (hlo' i))) hi.le,
      (div_le_iff₀ hi).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hb i) hk.le,hk',hlo i]
  have hu (i : Fin 3) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hp i).1,(hp i).2.trans (by norm_num)⟩
  have hs : ∑ i, p i ≤ 1 := by
    rw [Fin.sum_univ_three]
    linarith only [(hp 0).2,(hp 1).2,(hp 2).2]
  obtain ⟨s,hM,hm,harea⟩ := singles hf (fun i => hd.le.trans (hlo i)) hu hs
  have he : (fun i => p i * g i) = κ • h := by
    funext i
    exact div_mul_cancel₀ _ (hd.trans_le (hlo i)).ne'
  rw [he, spectral_smul] at hm
  refine ⟨s,hM,?_,?_,?_,harea⟩
  · rw [stress_spectral hf]
    exact hm
  · rw [hm,trace_smul,smul_eq_mul,spectral_trace hf,Fin.sum_univ_three]
    have hx : 3*d ≤ h 0 + h 1 + h 2 := by
      change 3*d ≤ stresses α g 0 + stresses α g 1 + stresses α g 2
      linarith only [hlo' 0, hlo' 1, hlo' 2]
    linarith only [mul_le_mul_of_nonneg_left hx hk.le]
  · rw [hm,trace_smul,smul_eq_mul,spectral_trace hf,Fin.sum_univ_three]
    have hx : h 0 + h 1 + h 2 ≤ 3*C := by linarith only [hb 0,hb 1,hb 2]
    linarith only [mul_le_mul_of_nonneg_left hx hk.le,hk'']

end Milton.P4.Patch
