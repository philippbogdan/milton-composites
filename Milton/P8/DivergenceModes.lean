import Milton.P8.GradientWave
import Milton.Common.Periodic.Parseval

/-!
At each nonzero frequency, the longitudinal part of the identity
is a strain jump of trace one and the transverse part is a stress
jump. Testing both summands in the orthogonal splitting recovers
the prescribed divergence one real Fourier coefficient at a time.
-/
noncomputable section
namespace Milton.P8.Divergence
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace
variable {d : ℕ} {c : Cell d} {z y : Field d} {H : V d} {g : X d → ℝ}

theorem longitudinal {n : X d} (hn : n ≠ 0) :
    ∃ F ∈ strainJump n, trace F = 1 ∧ eye d - F ∈ (strainJump n)ᗮ := by
  obtain ⟨m,hm,he⟩ := normalize_jump .void hn
  change strainJump n = strainJump m at he
  rw [he]
  let F := sym (fun i j => m i * m j)
  have hf (i j) : F.val (i,j) = m i * m j := by
    change (m i * m j + m j * m i) / 2 = _
    ring
  refine ⟨F,⟨m,fun i j => by rw [hf]; ring⟩,?_,?_⟩
  · simpa only [trace,hf,← sq,unitNormal] using hm
  · rw [mem_orthogonal_strainJump]
    intro i
    change ∑ j, ((eye d).val (i,j) - F.val (i,j)) * m j = 0
    simp only [hf,eye_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,← sq]
    rw [show ∑ j, m j ^ 2 = 1 from hm,mul_one,sub_self]

theorem trace_mode (hz : strain c 0 z) (hy : stress c H y)
    (he : ∀ᵐ x ∂c.avg, g x • eye d = z x + y x)
    {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ}
    (hw : WavePair c.lattice k u v a) (hk : k ≠ 0) :
    (∫ x, (trace (z x) - g x) * u x ∂c.avg) = 0 := by
  obtain ⟨F,hF,htr,hT⟩ := longitudinal (waveVector_ne c.lattice hk)
  have hs := hw.strain_mode hF
  have ht := hw.stress_mode hk hT
  calc
    _ = ∫ x, (⟪z x,u x • (eye d-F)⟫_ℝ - ⟪u x • F,y x⟫_ℝ) ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [← sub_eq_iff_eq_add'.mpr hx, v_inner_smul_right, inner_sub_right, inner_eye,
        v_inner_smul_left, inner_sub_right, v_inner_smul_right, inner_eye, htr,
        real_inner_comm F (z x)]
      ring
    _ = 0 := by
      rw [integral_sub (integrable_inner hz.1.2.1 ht.1.2.1)
        (integrable_inner hs.1.2.1 hy.1.2.1),strain_stress_work hz ht,
        strain_stress_work hs hy,inner_zero_left,inner_zero_left,sub_self]

theorem trace_eq (hz : strain c 0 z) (hy : stress c H y)
    (he : ∀ᵐ x ∂c.avg, g x • eye d = z x + y x)
    (hg : MemLp g 2 c.avg) (hm : (∫ x, g x ∂c.avg) = 0) :
    ∀ᵐ x ∂c.avg, trace (z x) = g x := by
  have ht : MemLp (fun x => trace (z x)) 2 c.avg := by
    simp only [← eye_inner]
    exact memLp_clm hz.1.2.1 (innerSL ℝ (eye d))
  let f (x) := trace (z x) - g x
  have hf : MemLp f 2 c.avg := ht.sub hg
  have h0 : (∫ x, f x ∂c.avg) = 0 := by
    unfold f
    rw [integral_sub (ht.integrable (by norm_num)) (hg.integrable (by norm_num)),hm,sub_zero]
    simp only [← eye_inner]
    rw [integral_inner (hz.1.2.1.integrable (by norm_num)),hz.1.2.2,inner_zero_right]
  have hs : HasSum (fun _ : Fin d → ℤ => (0:ℝ)) (∫ x, f x ^ 2 ∂c.avg) := by
    refine (periodicParseval c.lattice hf).congr_fun fun k => ?_
    by_cases hk : k = 0
    · subst k
      simp [wave,show (∫ x, f x ∂periodMeasure c.lattice) = 0 from h0]
    · symm
      change (∫ x, (trace (z x) - g x) * cw c.lattice k x ∂c.avg)^2 +
        (∫ x, (trace (z x) - g x) * sw c.lattice k x ∂c.avg)^2 = 0
      rw [trace_mode hz hy he (cw_pair _ _) hk,trace_mode hz hy he (sw_pair _ _) hk]
      norm_num
  have hn := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (f x)) hf.integrable_sq).mp (hs.unique hasSum_zero)
  filter_upwards [hn] with x hx using sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end Milton.P8.Divergence
