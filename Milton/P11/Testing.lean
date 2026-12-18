import Milton.P11.EdgeBounds
import Milton.P11.HexLimit

/-! Choosing one fixed geometry on which *all* the complementary
tests in the sequence have deviatoric cost at most 49/20. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

/-- Interior data before smoothing the six edge bands. -/
structure InteriorData (K : ℝ) (f : ℝ → X 2 → ℝ) : Prop where
  one : 1 ≤ K
  sm : ∀ b, Small b → ContDiff ℝ ∞ (f b)
  bound : ∀ b, Small b → ∀ z ∈ hex, BoundedAt K (f b) z
  close : ∀ b, Small b → ∀ e z, z ∈ hex → Near 9 b e z →
    CloseAt b K (f b) (baseEdge e) z
  exactCost : ∀ z ∈ hex, Regular z → ∀ᶠ b in 𝓝[>] (0 : ℝ),
    charge (airy (fun x => macroQuad 0 x + f b x) z) = idealCost z

variable {K C b : ℝ} {f : ℝ → X 2 → ℝ}

theorem InteriorData.potential_bound (hf : InteriorData K f) (hC : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, ∀ (p : RodData b C), ∀ n z, z ∈ hex →
      BoundedAt M (potential p (f b) n) z := by
  obtain ⟨N,hN,h⟩ := edge_bounds hC
  have hk := hf.one
  obtain ⟨M,hM,hm⟩ := blend_bounds (show 0 ≤ N+K by linarith)
  refine ⟨M,by linarith,fun b p n z hz => ?_⟩
  apply BoundedAt.local _ ((insideG_fits p (f b) n).germ hz)
  refine hm b 9 p.small _ _ (edgeG_smooth _ (p.gs n)) (hf.sm _ p.small) z
    ((hf.bound _ p.small z hz).mono (by linarith)) (fun e he => ?_)
  have hd := h b p n e z hz he
  exact ⟨hd.close.trans (hf.close _ p.small e z hz he).symm, hd.bound.mono (by linarith)⟩

private theorem macro_bound (hb : Small b) (i j : Fin 2) :
    |(macroH (b^2)).val (i,j)| ≤ 2 := by
  have ht := macro_hessian_bound hb 0 1 0
  simp only [macro_hessian,Fin.zero_ne_one,ite_false,abs_neg] at ht
  fin_cases i <;> fin_cases j <;> simp [macroH] <;> simpa [abs_mul] using ht

private theorem airy_bound {g : X 2 → ℝ} {z : X 2} {M : ℝ} (h : BoundedAt M g z)
    (i j : Fin 2) : |(airy g z).val (i,j)| ≤ M := by
  fin_cases i <;> fin_cases j <;> simp [airy] <;> exact h _ _

private theorem total_bound {g : X 2 → ℝ} {z : X 2} {M : ℝ}
    (hb : Small b) (hm : 1 ≤ M) (h : BoundedAt M g z) :
    ‖macroH (b^2)+airy g z‖ ≤ 2*(2+M) := by
  let H := macroH (b^2)+airy g z
  have ht (i j : Fin 2) : (H.val (i,j))^2 ≤ (2+M)^2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    exact (abs_add_le _ _).trans (add_le_add (macro_bound hb i j) (airy_bound h i j))
  change ‖H‖ ≤ _
  have he : ‖H‖^2 ≤ (2*(2+M))^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_sum]
    simp only [Fin.sum_univ_two]
    linarith [ht 0 0,ht 0 1,ht 1 0,ht 1 1]
  nlinarith

private theorem charge_bound {H : V 2} {M : ℝ} (h : ‖H‖ ≤ M) : |charge H| ≤ M^2 := by
  rw [abs_of_nonneg (charge_nonneg _),charge,real_inner_self_eq_norm_sq]
  exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

private theorem Regular.strict {z : X 2} (hr : Regular z) (e : Face) : distFace e z < 0 := by
  have hu : |u e.1 z| < 1 := by
    have hx : |horiz z| < 1 := hr.1
    have hh : |horiz z|+|vert z| < 2 := hr.2.1
    generalize e.1 = i
    fin_cases i
    · simpa [u,ca,da] using hx
    · norm_num [u,ca,da,abs_lt]
      constructor <;> linarith [le_abs_self (horiz z),neg_le_abs (horiz z),
        le_abs_self (vert z),neg_le_abs (vert z)]
    · norm_num [u,ca,da,abs_lt]
      constructor <;> linarith [le_abs_self (horiz z),neg_le_abs (horiz z),
        le_abs_self (vert z),neg_le_abs (vert z)]
  unfold distFace
  exact sub_neg.mpr ((le_abs_self _).trans_lt (by rw [abs_mul,abs_dir,one_mul]; exact hu))

private theorem Regular.interior {z : X 2} (hr : Regular z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ e, ¬ Near 9 b e z := by
  rw [eventually_all]
  intro e
  filter_upwards [(gt_mem_nhds (show 0 < -distFace e z / 9 by linarith [hr.strict e])
    ).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with b hb
  unfold Near
  linarith

private theorem charge_diff (b : ℝ) (u : V 2) :
    charge (macroH (b^2) + u) - charge (macroH 0 + u) =
      b^2 * (4 * Real.sqrt 3 * u.val (0,1) + 6*b^2) := by
  rw [charge_eq,charge_eq]
  simp [macroH]
  ring_nf
  rw [sqrt3_sq]
  ring

private theorem charge_diff_bound {g : X 2 → ℝ} {z : X 2}
    (hb : Small b) (h : BoundedAt K g z) :
    |charge (macroH (b^2) + airy g z) - charge (macroH 0 + airy g z)| ≤
      b^2 * (4 * Real.sqrt 3 * K + 6) := by
  rw [charge_diff, abs_mul, abs_of_nonneg (sq_nonneg b)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg b)
  · rw [abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (airy_bound h _ _) (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    linarith [hb.sq,hb.le]

private def width (n : ℕ) := (1:ℝ)/((n:ℝ)+1) * (1/1000)

private theorem small_width (n : ℕ) : Small (width n) := by
  unfold width
  refine ⟨by positivity,mul_le_of_le_one_left (by norm_num) ?_⟩
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem width_zero : Tendsto width atTop (𝓝 (0:ℝ)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := h.mul_const (1/1000)
  rw [zero_mul] at ht
  exact ht

private theorem width_right : Tendsto width atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_zero,Eventually.of_forall fun n => (small_width n).pos⟩

private theorem stress_limit (hf : InteriorData K f) (p : ∀ n, RodData (width n) C)
    (j : ℕ → ℕ) {z : X 2} (hz : z ∈ hex) (hr : Regular z) :
    Tendsto (fun n => charge (sheetStress (p n) (f (width n)) (j n) z))
      atTop (𝓝 (idealCost z)) := by
  have h0 : Tendsto (fun n => width n ^ 2 * (4 * Real.sqrt 3 * K + 6)) atTop (𝓝 0) := by
    simpa using (width_zero.pow 2).mul_const (4 * Real.sqrt 3 * K + 6)
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ h0
  filter_upwards [width_right.eventually hr.interior,
    width_right.eventually (hf.exactCost z hz hr)] with n he hs
  have hb := small_width n
  have heq : potential (p n) (f (width n)) (j n) =ᶠ[𝓝 z] f (width n) :=
    ((insideG_fits (p n) _ (j n)).germ hz).trans (blend_inner hb he _ _)
  rw [airy_add (macro_smooth _) (hf.sm _ hb), macro_airy] at hs
  rw [sheetStress,airy_local heq,← hs, Real.norm_eq_abs]
  exact charge_diff_bound hb (hf.bound _ hb z hz)

/-- One fixed width works for all indices of the stress sequence.
The only geometric requirement on the eventual solid is to contain
every safe point and its periodic copies. -/
theorem stiff_ready (hf : InteriorData K f) :
    ∃ b C, ∃ p : RodData b C, ∀ c : Cell 2, c.lattice = tri →
      (∀ z ∈ hex, Safe b p.S z → z ∈ c.solid) → Stiff c := by
  obtain ⟨C,hC,h⟩ := rodData_available
  let p := fun n => Classical.choice (h (width n) (small_width n))
  obtain ⟨M,hM,hm⟩ := hf.potential_bound hC
  let Y := fun n j => sheetStress (p n) (f (width n)) j
  have hp (n j) : periodic tri (Y n j) :=
    sheetStress_periodic _ _ (hf.sm _ (small_width n)) _
  have hb (n j z) (hz : z ∈ hex) : ‖Y n j z‖ ≤ 2*(2+M) :=
    total_bound (small_width n) hM (hm _ (p n) j z hz)
  obtain ⟨n,hn⟩ := hex_limit (fun n j z => charge (Y n j z)) ((2*(2+M))^2)
    (fun n j => continuous_charge.comp (sheetStress_smooth _ _
      (hf.sm _ (small_width n)) _).continuous)
    (fun n j m x => congrArg charge (hp n j m x))
    (fun n j z hz => charge_bound (hb n j z hz)) (fun j _ hz hr => stress_limit hf p j hz hr)
  refine ⟨width n,C,p n,fun c hc hs => ?_⟩
  refine stiff_of_stresses (Y := Y n) (K := 2*(2+M)) ?_ (macro_pair ((width n)^2)) ?_ ?_ ?_
  · intro j
    exact airy_stress c (potential_smooth _ _ (hf.sm _ (small_width n)) j)
      (by rw [hc]; exact potential_periodic _ _ j) _
  · intro j x
    obtain ⟨m,hm⟩ := cover_hex x
    rw [← period_sub (hp n j) m x]
    exact hb _ _ _ hm
  · intro j
    rw [Cell.avg,hc]
    exact hn j
  · intro x hx
    obtain ⟨m,hm⟩ := cover_hex x
    have hh : x - shift m ∉ c.solid := by
      have hr : periodic tri (fun z => z ∈ c.solid) := hc ▸ c.repeats
      rw [show (x - shift m ∈ c.solid) = _ from period_sub hr m x]
      exact hx
    have ht := sheetStress_hole (p n) (f (width n)) hm (fun h => hh (hs _ hm h))
    filter_upwards [ht] with j hj
    rw [← period_sub (hp n j) m x]
    exact hj

end Milton.P11
