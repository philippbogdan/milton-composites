import Milton.P8.Repeat
import Milton.P8.FrameData
import Milton.P8.ReleaseLimit

/-! The physical compression argument. Every member of the approximating
sequence is a single regular periodic cell used for all readings. The
remaining geometric inputs are listed explicitly at the end. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped InnerProductSpace

variable {d n : ℕ} {D A S B : Tensor d} {p : Phase}
  {R : Submodule ℝ (V d)} {f ε : ℝ} {c c' : Cell d} {K U : Set (X d)}

private theorem repeat_cost_le {b q s r t C : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) (hs' : s ≤ 1) (hl : 1 - 2 * ε ≤ s)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hb : b ≤ q + ε * C) (hr : r ≤ t + ε) :
    b - s * q + s * r ≤ t + ε * (C + 1 + 2 * q) := by
  linarith only [hb, mul_le_mul_of_nonneg_right hl hq, mul_le_mul_of_nonneg_left hr hs,
    mul_le_mul_of_nonneg_right hs' (add_nonneg ht hε.le)]

private theorem repeat_fraction {s u b : ℝ}
    (hs' : s ≤ 1) (hl : 1 - 2 * ε ≤ s) (hb : 1 - ε ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hu' : 0 ≤ 1 - u) (hf : |u - f| ≤ ε) :
    |b - s * (1 - u) - f| ≤ 4 * ε := by
  have hp := mul_nonneg (sub_nonneg.mpr hs') hu'
  have hq := mul_le_of_le_one_right (sub_nonneg.mpr hs') (sub_le_self 1 hu)
  obtain ⟨ha,hc⟩ := abs_le.mp hf
  rw [abs_le]
  constructor <;> linarith

/-- Estimates from independent primal and dual probes, the latter
chosen in the retained space. No positive lower bound on S is needed. -/
structure ReleaseTrial (p : Phase) (D A S : Tensor d) (f ε : ℝ)
    (F : Fin n → V d) (c : Cell d) (B : Tensor d) : Prop where
  regular : c.avg (frontier c.solid) = 0
  actual : response c p D B
  fraction : |c.frac - f| ≤ 4 * ε
  primal : ∀ i, let G := A.inverse (S (F i))
    quad B G ≤ quad S (F i) + ε * (0 + 1 + 2 * quad D G)
  released : ∀ i, let E := F i - A.inverse (S (F i))
    quad B E ≤ ε * (‖D‖ * ‖E‖ ^ 2)
  dual : ∀ i, let H := S (F i)
    quad S (F i) - ε * (‖D.inverse‖ * ‖H‖ ^ 2 + 1 + 2 * quad D.inverse H) ≤
      quad B (F i)

theorem FrameData.trial (h : FrameData p R ε c K)
    (hloc : LocalTests) (hd : dimOK d) (hD : pd D) (ha : pd A)
    (hA : A ∈ joint p D f) (hS : Compressed A S R) (hε : 0 < ε)
    (F : Fin n → V d) : ∃ c' B, ReleaseTrial p D A S f ε F c' B := by
  let H := fun i => S (F i)
  let G := fun i => A.inverse (H i)
  obtain ⟨U,hi⟩ := joint_insert hloc hd hD ha hA (fun c => dual_characterization c p) G H hε
  obtain ⟨m,q,hq,hdis,hcov⟩ := pack_open hd c.lattice K h.openK h.inside hε
  obtain ⟨c',hfill⟩ := fill_cells c q hdis (fun i => (hq i).trans h.solid)
    (fun _ => U) (fun _ => hi.inside) (fun _ => hi.measurable)
  obtain ⟨B,hB⟩ := response_exists c' p hD
  let s := ∑ i, (q i).share
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => (Patch.share_pos _).le
  have hs' : s ≤ 1 := share_sum_le_one q hdis
  have hl : 1 - 2 * ε ≤ s := by
    change c.avg.real K - ε < s at hcov
    linarith only [h.large, hcov]
  have ht := (hS.psd ha).2
  refine ⟨c', B, hfill.regular h.regular (fun _ => hi.regular), hB, ?_, ?_, ?_, ?_⟩
  · rw [hfill.const_frac]
    apply repeat_fraction hs' hl (h.large.trans (measureReal_mono h.solid))
      (frac_le_one c) measureReal_nonneg _ hi.fraction
    change 0 ≤ 1 - cubeFrac U
    rw [cubeFrac_eq hi.inside hi.measurable]
    exact measureReal_nonneg
  · intro i
    obtain ⟨z,hz,hcost⟩ := hi.upper i
    have hp := hfill.const_primal hB hz
    rw [sub_mul] at hp
    have hq := (pd_psd hD).2 (G i)
    have hbase : c.frac * quad D (G i) ≤ quad D (G i) + ε * 0 := by
      simpa using mul_le_of_le_one_left hq (frac_le_one c)
    change cubeCost U D z ≤ quad A (A.inverse (S (F i))) + ε at hcost
    rw [hS.primal_value ha] at hcost
    exact hp.trans (repeat_cost_le hε hs hs' hl hq (ht _) hbase hcost)
  · intro i
    have hsub : c'.solid ⊆ c.solid := by rw [hfill.solid]; exact sdiff_subset
    exact h.release hfill.lattice hsub hD hB _ (hS.eliminated _)
  · intro i
    obtain ⟨y,hy,hyK,hye⟩ := h.recovery _ (hS.retained (F i))
    obtain ⟨z,hz,hu,hcost⟩ := hi.lower i
    obtain ⟨y',hy',he⟩ := hfill.const_dual D.inverse hy (fun j => by
      filter_upwards [hyK] with x hx using fun hx' => hx (hq j hx')) hz hu
    change cubeCost U D.inverse z ≤ quad A.inverse (S (F i)) + ε at hcost
    rw [hS.dual_value] at hcost
    have hbase := energy_recovery (inverse_pd hD).1 hy hye
    have hupper := repeat_cost_le hε hs hs' hl ((pd_psd (inverse_pd hD)).2 _) (ht _) hbase hcost
    have hlower := dual_bound hD hB hy' (F i)
    rw [he, ← quad] at hlower
    dsimp only
    change 2 * quad S (F i) - (energy c D.inverse y - s * quad D.inverse (S (F i)) +
      s * cubeCost U D.inverse z) ≤ quad B (F i) at hlower
    linarith only [hlower, hupper]

/-- Passage to the physical joint closure from the common frames. The
fraction is allowed to vary in this proposition, even when the limit is 1. -/
theorem Compressed.joint (hS : Compressed A S R)
    (hloc : LocalTests) (hd : dimOK d) (hD : pd D) (ha : pd A)
    (hA : A ∈ Milton.P8.joint p D f)
    (hframe : ∀ ε : ℝ, 0 < ε → ∃ c K, FrameData p R ε c K) :
    S ∈ Milton.P8.joint p D f := by
  let r := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b := stdOrthonormalBasis ℝ (V d)
  have hseq (k : ℕ) : ∃ c' B, ReleaseTrial p D A S f (r k) (probe b) c' B := by
    obtain ⟨c,K,h⟩ := hframe _ (hr k)
    exact h.trial hloc hd hD ha hA hS (hr k) _
  choose c B h using hseq
  have hf : Tendsto (fun k => (c k).frac) atTop (𝓝 f) := by
    have h1 : Tendsto (fun k => f - 4 * r k) atTop (𝓝 f) := by
      simpa using (tendsto_const_nhds (x := f)).sub (hr0.const_mul 4)
    have h2 : Tendsto (fun k => f + 4 * r k) atTop (𝓝 f) := by
      simpa using (tendsto_const_nhds (x := f)).add (hr0.const_mul 4)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun k => by linarith only [(abs_le.mp (h k).fraction).1])
      (fun k => by linarith only [(abs_le.mp (h k).fraction).2])
  have hB : Tendsto B atTop (𝓝 S) := by
    apply tendsto_of_probe b hS.symm (fun k => (h k).actual.1)
    intro i
    exact release_squeeze hr0 (fun k => response_psd hD (h k).actual)
      (fun k => (h k).primal i) (fun k => (h k).released i) (fun k => (h k).dual i)
  exact mem_closure_of_tendsto (hf.prodMk_nhds hB)
    (Eventually.of_forall fun k => ⟨c k,(h k).regular,rfl,(h k).actual⟩)

theorem short_joint (hloc : LocalTests) (hpor : PorousFrames) (hrig : RigidReleaseContact)
    (hd : dimOK d) (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    {e : V d} (he : ‖e‖ = 1) : short A e ∈ joint p D f := by
  have he' : e ≠ 0 := fun hz => by simp [hz] at he
  apply (short_compressed ha he').joint hloc hd hD ha hA
  intro ε hε
  cases p with
  | void =>
    obtain ⟨c,K,h⟩ := hpor d hd e he ε hε
    exact ⟨_,_,h.data he⟩
  | rigid =>
    obtain ⟨c,U,h⟩ := hrig d hd e he ε hε
    exact ⟨_,_,h.data hε⟩

theorem lemma87_of_frames (hloc : LocalTests) (hpor : PorousFrames)
    (hrig : RigidReleaseContact) : Lemma87 := by
  intro d hd C hC p D f A ha hA e he
  exact short_joint hloc hpor hrig hd (material_pd p hC) ha hA he

end Milton.P8
