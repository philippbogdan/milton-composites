import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Milton.P8.DualExists
import Milton.P8.GlueFields

/-! Whole-period L² limits, independent of which part of the period
will be counted as solid. The differential condition passes to the
limit by the characterization in terms of orthogonality. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {p : Phase} {H : V d} {z : Field d}

def Rep (c : Cell d) (p : Phase) (H : V d) (u : Full c) : Prop :=
  ∃ z, primal c p H z ∧ ⇑u =ᵐ[c.avg] z

def asLp (h : primal c p H z) : Full c :=
  (primal_atMean h).2.1.toLp z

theorem asLp_ae (h : primal c p H z) : ⇑(asLp h) =ᵐ[c.avg] z :=
  (primal_atMean h).2.1.coeFn_toLp

theorem asLp_sq (h : primal c p H z) :
    ‖asLp h‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 ∂c.avg :=
  toLp_sq_eq z (primal_atMean h).2.1

theorem asLp_sub {F : V d} {w : Field d} (h : primal c p H z) (hw : primal c p F w) :
    asLp (primal_sub h hw) = asLp h - asLp hw := by
  apply Lp.ext
  filter_upwards [asLp_ae (primal_sub h hw),Lp.coeFn_sub (asLp h) (asLp hw),
    asLp_ae h,asLp_ae hw] with x hx hsub hz hw'
  rw [hx,hsub,Pi.sub_apply,Pi.sub_apply,hz,hw']

theorem rep_add {u v : Full c} {F : V d} (hu : Rep c p F u) (hv : Rep c p H v) :
    Rep c p (F + H) (u + v) := by
  obtain ⟨z,hz,he⟩ := hu
  obtain ⟨w,hw,he'⟩ := hv
  refine ⟨_,primal_add hz hw,?_⟩
  filter_upwards [Lp.coeFn_add u v,he,he'] with x hx hz' hw'
  rw [hx,Pi.add_apply,Pi.add_apply,hz',hw']

theorem rep_sub {u v : Full c} {F : V d} (hu : Rep c p F u) (hv : Rep c p H v) :
    Rep c p (F - H) (u - v) := by
  obtain ⟨z,hz,he⟩ := hu
  obtain ⟨w,hw,he'⟩ := hv
  refine ⟨_,primal_sub hz hw,?_⟩
  filter_upwards [Lp.coeFn_sub u v,he,he'] with x hx hz' hw'
  rw [hx,Pi.sub_apply,Pi.sub_apply,hz',hw']

theorem rep_sum {ι : Type} (s : Finset ι) (f : ι → Full c)
    (h : ∀ i, Rep c p 0 (f i)) : Rep c p 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨_,primal_const c p 0,Lp.coeFn_zero _ _ _⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [add_zero] using rep_add (h i) ih

theorem rep_work {F : V d} {u : Full c} (hz : primal c p F z)
    (hu : Rep c p.other H u) :
    ⟪asLp hz,u⟫_ℝ = ⟪F,H⟫_ℝ := by
  obtain ⟨y,hy,he⟩ := hu
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (work hz hy)
  filter_upwards [asLp_ae hz,he] with x hx hy'
  rw [hx,hy']

theorem rep_of_work {u : Full c}
    (h : ∀ (F : V d) (z : Field d) (hz : primal c p F z),
      ⟪asLp hz,u⟫_ℝ = ⟪F,H⟫_ℝ) :
    Rep c p.other H u := by
  obtain ⟨y,hp,he⟩ := periodic_representative c (⇑u)
  have hm := (memLp_congr_ae he).mpr (Lp.memLp u)
  have hw (F : V d) (z : Field d) (hz : primal c p F z) :
      (∫ x, ⟪z x, y x⟫_ℝ ∂c.avg) = ⟪F,H⟫_ℝ := by
    rw [← h F z hz,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [asLp_ae hz,he] with x hx hy
    rw [hx,hy]
  have hmean : (∫ x, y x ∂c.avg) = H := by
    apply ext_inner_left ℝ
    intro F
    rw [← integral_inner (hm.integrable (by norm_num))]
    exact hw _ _ (primal_const _ _ _)
  refine ⟨y,dual_characterization c p ⟨hp,hm,hmean⟩ ?_,he.symm⟩
  exact fun z hz => (hw _ _ hz).trans (inner_zero_left H)

theorem rep_limit {u : ℕ → Full c} {v : Full c}
    (hu : ∀ n, Rep c p H (u n)) (h : Tendsto u atTop (𝓝 v)) :
    Rep c p H v := by
  suffices ∀ q : Phase, (∀ n, Rep c q.other H (u n)) → Rep c q.other H v by
    cases p
    · exact this .rigid hu
    · exact this .void hu
  intro q hq
  apply rep_of_work
  intro F z hz
  have ht := (tendsto_const_nhds (x := asLp hz)).inner (𝕜 := ℝ) h
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (rep_work hz (hq n)).symm))

def cost (D : Tensor d) (u : Full c) : ℝ := ⟪u,D.compLpL 2 c.avg u⟫_ℝ

theorem continuous_cost (c : Cell d) (D : Tensor d) :
    Continuous (cost (c := c) D) :=
  continuous_id.inner (𝕜 := ℝ) (D.compLpL 2 c.avg).continuous

theorem cost_eq (D : Tensor d) {c' : Cell d} {u : Full c}
    (hL : c'.lattice = c.lattice) (he : ⇑u =ᵐ[c.avg] z)
    (hs : ∀ᵐ x ∂c.avg, x ∉ c'.solid → z x = 0) :
    cost D u = energy c' D z := by
  rw [cost,L2.inner_def,energy,show c'.avg = c.avg by simp only [Cell.avg,hL]]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [D.coeFn_compLpL u,he] with x hx hz
    rw [hx,hz,quad]
  · filter_upwards [hs] with x hx using fun hn => by rw [hx hn,quad_at_zero]

/-! Passing pointwise restrictions and an L² cost bound to compatible
limits on fixed bars. -/

theorem primal_closed_bounds {z : ℕ → Field d} {K : Set (X d)} {b : ℝ}
    (h : ∀ n : ℕ, primal c p H (z n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖z n x - z m x‖ ^ 2 ∂c.avg) ≤ ε)
    (he : ∀ᵐ x ∂c.avg, x ∉ c.solid → ∀ᶠ n in atTop, z n x = 0)
    (hk : ∀ᵐ x ∂c.avg, x ∈ K → ∀ᶠ n in atTop, z n x = H)
    (hb : ∀ n, (∫ x, ‖z n x - H‖ ^ 2 ∂c.avg) ≤ b) :
    ∃ y, primal c p H y ∧ (∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0) ∧
      (∀ᵐ x ∂c.avg, x ∈ K → y x = H) ∧ (∫ x, ‖y x - H‖ ^ 2 ∂c.avg) ≤ b := by
  have hc : CauchySeq (fun n => asLp (h n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := ht (ε^2/2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    apply (sq_lt_sq₀ (dist_nonneg (x := asLp (h n)) (y := asLp (h m))) hε.le).mp
    rw [L2_dist_sq _ _ (asLp_ae (h n)) (asLp_ae (h m))]
    exact (hN n hn m hm).trans_lt (half_lt_self (by positivity))
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  have hz : ∀ n, Rep c p H (asLp (h n)) := fun n => ⟨_,h n,asLp_ae (h n)⟩
  obtain ⟨y,hy,he'⟩ := rep_limit hz hu
  obtain ⟨m,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have ha' : ∀ᵐ x ∂c.avg, ∀ n, asLp (h n) x = z n x :=
    ae_all_iff.mpr fun n => asLp_ae _
  have hex : ∀ᵐ x ∂c.avg, ∀ A, (∀ᶠ n in atTop, z n x = A) → y x = A := by
    filter_upwards [he',ha,ha'] with x hx' hlim hval
    intro A hU
    rw [← hx']
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.tendsto_atTop.eventually hU] with k hk'
    exact ((hval (m k)).trans hk').symm
  refine ⟨y,hy,?_,?_,?_⟩
  · filter_upwards [hex,he] with x hx h₀ using fun hh => hx _ (h₀ hh)
  · filter_upwards [hex,hk] with x hx h₀ using fun hh => hx _ (h₀ hh)
  · have ha₀ := asLp_ae (primal_const c p H)
    rw [← L2_dist_sq _ _ he' ha₀]
    apply le_of_tendsto ((hu.dist (tendsto_const_nhds (x := asLp (primal_const c p H)))).pow 2)
    filter_upwards with n
    rw [L2_dist_sq _ _ (asLp_ae (h n)) ha₀]
    exact hb n

end Milton.P8.Transport
