import Milton.P8.Upper
import Milton.P8.PositiveMoment

/-!
Strict approximation at the same fraction, including singular targets,
and preservation of the strict inequality on decreasing the fraction.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {A T D M N R : Tensor d} {f ε : ℝ}

theorem test_of_strict (hf : 0 < f) (hf1 : f < 1)
    (h : strictBound p D f T) : test p D f T := by
  obtain ⟨ht,R,M,hr,hm,hu⟩ := h
  exact (test_iff_bound p D hf hf1 T).mpr ⟨ht,R,M,hr,hm,pd_psd hu⟩

def perturb (T B : Tensor d) (ε : ℝ) : Tensor d :=
  (1 - ε) • T + (ε/2) • B

theorem perturb_strict (hf : 0 < f) (hf1 : f < 1) (hT : psd T)
    (hr : root D R) (hm : M ∈ moments p R) (hn : N ∈ moments p R)
    (hu : psd (upper R f M - T)) (hN : pd N) (he : 0 < ε) (he1 : ε < 1) :
    pd (perturb T (upper R f N) ε) ∧ strictBound p D f (perturb T (upper R f N) ε) := by
  have hp := upper_pd hr.1 hN hf hf1
  have hpd : pd (perturb T (upper R f N) ε) :=
    psd_add_pd (psd_smul (sub_nonneg.mpr he1.le) hT) (pd_smul (half_pos he) hp)
  have hab : 1 - ε + ε = 1 := sub_add_cancel _ _
  have hmix : (1 - ε) • M + ε • N ∈ moments p R :=
    convex_convexHull ℝ _ hm hn (sub_nonneg.mpr he1.le) he.le hab
  refine ⟨hpd,pd_psd hpd,R,_,hr,hmix,
    selfAdj_sub (upper_selfAdj hr.1 (moment_psd hmix) hf hf1) hpd.1,?_⟩
  intro x hx
  have hle := (psd_sub_iff (upper_selfAdj hr.1 (moment_psd hm) hf hf1) hT.1).mp hu x
  have hconc := upper_mix_le hr.1 (moment_psd hm) (pd_psd hN) hf hf1
    (sub_nonneg.mpr he1.le) he.le hab x
  rw [quad_sub,perturb,quad_add,quad_smul,quad_smul]
  linarith only [hconc, mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr he1.le),
    mul_pos he (hp.2 x hx)]

theorem perturb_tendsto (T B : Tensor d) :
    Tendsto (perturb T B) (𝓝[>] 0) (𝓝 T) := by
  have h : Continuous (perturb T B) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      ((continuous_id.div_const 2).smul continuous_const)
  have hz : perturb T B 0 = T := by
    simp [perturb]
    exact zero_smul ℝ B
  have ht := h.tendsto 0
  rw [hz] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem strict_approx (hd : dimOK d) (hf : 0 < f) (hf1 : f < 1)
    (hT : test p D f T) :
    T ∈ closure {U : Tensor d | pd U ∧ strictBound p D f U} := by
  obtain ⟨ht,R,M,hr,hm,hu⟩ := (test_iff_bound p D hf hf1 T).mp hT
  obtain ⟨N,hn,hN⟩ := moments_pd_exists hd p hr.1
  apply mem_closure_of_tendsto (perturb_tendsto T (upper R f N))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with ε he
  exact perturb_strict hf hf1 ht hr hm hn hu hN he.1 he.2

theorem eventually_pd_of_selfAdj {ι : Type*} {l : Filter ι} {U : ι → Tensor d}
    (ha : pd A) (hu : Tendsto U l (𝓝 A)) (hs : ∀ᶠ k in l, selfAdj (U k)) :
    ∀ᶠ k in l, pd (U k) := by
  classical
  let W := fun k => if selfAdj (U k) then U k else A
  have heq : U =ᶠ[l] W := hs.mono fun k h => (ite_eq_left h).symm
  have hw : ∀ k, selfAdj (W k) := by
    intro k
    unfold W
    split
    · assumption
    · exact ha.1
  filter_upwards [eventually_pd ha (hu.congr' heq) hw, heq] with k hk hk'
  rwa [hk']

/-- Start on the lower-fraction side, so later packing can use a solid rim. -/
theorem strict_shift (hf : 0 < f) (hf1 : f < 1) (hs : strictBound p D f T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < f ∧ strictBound p D (f-δ) T := by
  obtain ⟨ht,R,M,hr,hm,hpd⟩ := hs
  have hg : Tendsto (fun δ => f - δ) (𝓝[>] 0) (𝓝 f) := by
    have h := ((continuous_const (y := f)).sub continuous_id).tendsto (0:ℝ)
    change Tendsto (fun δ => f - δ) (𝓝 0) (𝓝 (f-0)) at h
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hu := tendsto_upper hr.1 (moment_psd hm) hf hf1 tendsto_const_nhds hg
  have hdiff : ∀ᶠ δ in 𝓝[>] (0:ℝ), selfAdj (upper R (f-δ) M - T) := by
    filter_upwards [Ioo_mem_nhdsGT hf] with δ hδ
    exact selfAdj_sub (upper_selfAdj hr.1 (moment_psd hm) (sub_pos.mpr hδ.2)
      (lt_trans (sub_lt_self _ hδ.1) hf1)) ht.1
  filter_upwards [Ioo_mem_nhdsGT hf,
    eventually_pd_of_selfAdj hpd (hu.sub tendsto_const_nhds) hdiff] with δ hδ h
  exact ⟨hδ.2,ht,R,M,hr,hm,h⟩

end Milton.P8
