import Milton.P4.Attach
import Milton.Targets.P4

/-!
A product closure can use varying fractions as well as different trees.
Right slopes recover the fractions uniformly. The Lipschitz bound for
a tree then allows the three test points to move with its own fraction.
-/

noncomputable section
namespace Milton.P4
open Filter Set
open scoped Topology

namespace Tree

abbrev ValidTree := {a : T // a.Valid}

def oneRatio : Ratio := ⟨1, show (0:ℝ) < 1 from one_pos⟩

def sec (K : Ratio → ℝ) (z : Ratio) : ℝ := (K z - 1) / (z.val - 1)

theorem sec_bounds (a : ValidTree) (z : Ratio) (hz : oneRatio < z) :
    sec (reading a.val) z ≤ a.val.frac ∧ a.val.frac ≤ z.val * sec (reading a.val) z := by
  obtain ⟨h₁,h₂⟩ := reading_bounds a.property z
  have hp : 0 < z.val - 1 := sub_pos.mpr hz
  have hq : 0 < z.val := z.property
  unfold sec
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · field_simp at h₁ ⊢
    linarith

variable {K : Ratio → ℝ} {L : Filter ValidTree} {f b t β x : ℝ}

theorem sec_tendsto {ι : Type} {m : Filter ι} {s : ι → Ratio → ℝ}
    (hs : Tendsto s m (𝓝 K)) (z : Ratio) :
    Tendsto (fun i => sec (s i) z) m (𝓝 (sec K z)) :=
  ((tendsto_pi_nhds.mp hs z).sub_const _).div_const _

theorem frac_tendsto (hK : slope K f)
    (h : Tendsto (fun a : ValidTree => reading a.val) L (𝓝 K)) :
    Tendsto (fun a : ValidTree => a.val.frac) L (𝓝 f) := by
  have hq : Tendsto (sec K) (𝓝[>] oneRatio) (𝓝 f) := hK
  have hz : ∀ᶠ z in 𝓝[>] oneRatio, oneRatio < z := self_mem_nhdsWithin
  have hv : Tendsto (fun z : Ratio => z.val) (𝓝[>] oneRatio) (𝓝 1) :=
    (continuous_subtype_val.tendsto oneRatio).mono_left nhdsWithin_le_nhds
  have hx := hv.mul hq
  rw [one_mul] at hx
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨z,hz',hy'⟩ := (hz.and (hq.eventually (lt_mem_nhds hy))).exists
    filter_upwards [(sec_tendsto h z).eventually (lt_mem_nhds hy')] with a ha
    exact ha.trans_le (sec_bounds a z hz').1
  · intro y hy
    obtain ⟨z,hz',hy'⟩ := (hz.and (hx.eventually (gt_mem_nhds hy))).exists
    filter_upwards [((sec_tendsto h z).const_mul z.val).eventually (gt_mem_nhds hy')] with a ha
    exact (sec_bounds a z hz').2.trans_lt ha

def test (x : ℝ) : Ratio := ⟨1 + |x|, add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)⟩

theorem moving (h : Tendsto (fun a : ValidTree => reading a.val) L (𝓝 K))
    {u : ValidTree → ℝ} (hu : Tendsto u L (𝓝 x)) :
    Tendsto (fun a => reading a.val (test (u a))) L (𝓝 (K (test x))) := by
  have he : Tendsto (fun a => ‖reading a.val (test (u a)) - reading a.val (test x)‖)
      L (𝓝 0) := by
    have hh := (hu.abs.sub_const |x|).abs
    rw [sub_self, abs_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall (fun a => norm_nonneg _)) (.of_forall (fun a => ?_))
    have htest (v : ℝ) : 1 ≤ (test v).val := le_add_of_nonneg_right (abs_nonneg v)
    have hle := reading_lipschitz a.property (htest (u a)) (htest x)
    rw [Real.norm_eq_abs]
    simpa only [test, add_sub_add_left_eq_sub] using hle
  have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr he
  have hs := h0.add (tendsto_pi_nhds.mp h (test x))
  simpa only [sub_add_cancel, zero_add] using hs

def scoreAt (t b : ℝ) (K : Ratio → ℝ) :=
  score b t (K (test (1/b))) (K (test (2/b)))

def weakAt (b : ℝ) (K : Ratio → ℝ) :=
  3 * (K (test (b^4)) - 1 - (1-b)*b^4 + (1-b)*b*(b^4)^2/3) / (b^2 * (b^4)^3)

theorem scoreAt_eq (hb : 0 < b) :
    scoreAt t b K = score b t (K (high b 1 hb one_pos)) (K (high b 2 hb (by norm_num))) := by
  have he (c : ℝ) (hc : 0 < c) : test (c/b) = high b c hb hc :=
    Subtype.ext (by simp only [test, high, abs_of_pos (div_pos hc hb)])
  rw [scoreAt, he 1 one_pos, he 2 (by norm_num)]

theorem weakAt_eq (hb : 0 < b) : weakAt b K = weak b hb K := by
  have he : test (b^4) = low b hb :=
    Subtype.ext (by simp only [test, low, abs_of_pos (pow_pos hb 4)])
  rw [weakAt, he]
  rfl

theorem test_tendsto (hb : 0 < b) (hb' : b < 1) (t : ℝ)
    (h : Tendsto (fun a : ValidTree => reading a.val) L (𝓝 K))
    {u : ValidTree → ℝ} (hu : Tendsto u L (𝓝 b)) :
    Tendsto (fun a => scoreAt t (u a) (reading a.val)) L (𝓝 (scoreAt t b K)) ∧
    Tendsto (fun a => weakAt (u a) (reading a.val)) L (𝓝 (weakAt b K)) := by
  have hf := hu.const_sub 1
  have hfirst := moving h ((tendsto_const_nhds (x := (1:ℝ))).div hu hb.ne')
  have hsecond := moving h ((tendsto_const_nhds (x := (2:ℝ))).div hu hb.ne')
  have hw := moving h (hu.pow 4)
  have hp : 0 < 1-b := sub_pos.mpr hb'
  have h1 := (((hfirst.sub_const 1).mul hu).div hf hp.ne').const_sub 1
  have h2 := (((hsecond.sub_const 1).mul hu).div (hf.mul_const 2)
    (by positivity)).const_sub 1
  constructor
  · exact (((h1.const_mul (6*(1+t)^2)).const_sub 1).add
      (h2.const_mul (3/2*(1+2*t)^2))).div hu hb.ne'
  · exact ((((hw.sub_const 1).sub (hf.mul (hu.pow 4))).add
      (((hf.mul hu).mul ((hu.pow 4).pow 2)).div_const 3)).const_mul 3).div
      ((hu.pow 2).mul ((hu.pow 4).pow 3)) (by positivity)


theorem extract (hx : 0 < x) (hb : 0 < b) (hb' : b < 1/2) (ht : 1/3 < t) (ht' : t < 1/2)
    (hK : slope K (1-b)) (hscore : scoreAt t b K ≤ β)
    (hgap : β + x ≤ floorValue t)
    (hweak : t + β - Real.sqrt b ≤ weakAt b K)
    (hcl : K ∈ closure (reading '' {a | a.Valid})) :
    ∃ (d q : ℝ) (s : Sample (Label d)), Control t q s ∧ d < 2*b ∧ q + x/2 ≤ floorValue t := by
  let L := comap (fun a : ValidTree => reading a.val) (𝓝 K)
  have : L.NeBot := by
    apply Filter.comap_neBot
    intro U hU
    obtain ⟨y,⟨a,ha,rfl⟩,hy⟩ :=
      ((mem_closure_iff_frequently.mp hcl).and_eventually hU).exists
    exact ⟨⟨a,ha⟩, hy⟩
  have hv : Tendsto (fun a : ValidTree => reading a.val) L (𝓝 K) := tendsto_comap
  let d : ValidTree → ℝ := fun a => 1 - a.val.frac
  have hd : Tendsto d L (𝓝 b) := by
    simpa only [sub_sub_cancel] using (frac_tendsto hK hv).const_sub 1
  obtain ⟨hB,hW⟩ := test_tendsto hb (by linarith) t hv hd
  have hBW := (((hB.const_add t).sub (hd.sqrt.const_mul 2))).eventually_lt hW
    (show t + scoreAt t b K - 2*Real.sqrt b < weakAt b K by linarith [Real.sqrt_pos.mpr hb])
  have hBx := (hB.add_const (x/2)).eventually (gt_mem_nhds
    (show scoreAt t b K + x/2 < floorValue t by linarith))
  have hbound := (hd.eventually (lt_mem_nhds hb)).and
    ((hd.eventually (gt_mem_nhds hb')).and (hd.eventually
      (gt_mem_nhds (show b < 2*b by linarith))))
  obtain ⟨a, h₁, h₂, hd₀, hd₁, hd₂⟩ := (hBW.and (hBx.and hbound)).exists
  have hf : a.val.frac = 1-d a := by simp only [d, sub_sub_cancel]
  obtain ⟨s,hbal,hbudget,hm⟩ := tests hd₀ (by linarith : d a < 1) a.property hf
    (show 0 < t by linarith)
  let q := scoreAt t (d a) (reading a.val)
  change q + x/2 < floorValue t at h₂
  change t + q - 2 * Real.sqrt (d a) < weakAt (d a) (reading a.val) at h₁
  refine ⟨d a, q, s, ⟨hbal, hd₀, hd₁.le, ht, ht', ?_, ?_, ?_⟩, hd₂, h₂.le⟩
  · unfold floorValue at h₂
    nlinarith [sq_nonneg (t-1/3)]
  · rw [← scoreAt_eq hd₀] at hbudget
    exact hbudget
  · rw [weakAt_eq hd₀] at h₁
    exact h₁.le.trans hm

end Tree

/-- A power rate for signed areas, uniform over the entire relaxed class. -/
def UniformArea : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {δ b t β : ℝ} {s : Sample (Label b)},
    0 < δ → δ < r → b ≤ δ^1000 → Control t β s → s.E (badArea t) ≤ C*δ

theorem separation_of_area (hu : UniformArea) (hw : Witness) : Answer := by
  rcases hu with ⟨C,r,hC,hr,hu⟩
  let ε := min (min (1/4) r) ((16+8*C)⁻¹)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x,b,t,β,S,K,hb,hx,hxε,hx1,hbx,ht,ht',hs,_,hK,hscore,hgap,hweak⟩ :=
    hw 2001 (by decide) ε hε
  have hx' : x < 1/4 := (lt_min_iff.mp (lt_min_iff.mp hxε).1).1
  have hr' : x < r := (lt_min_iff.mp (lt_min_iff.mp hxε).1).2
  have hC' : x * (16+8*C) < 1 := by
    rw [← lt_div_iff₀ (by positivity), one_div]
    exact (lt_min_iff.mp hxε).2
  have hb' : b < 1/2 := by
    have he := pow_le_pow_of_le_one hx.le hx1.le (show 1 ≤ 2001 by decide)
    rw [pow_one] at he
    linarith
  refine ⟨S,K,hs,?_⟩
  intro hcl
  rw [← Tree.scoreAt_eq hb] at hscore
  rw [← Tree.weakAt_eq hb] at hweak
  obtain ⟨d,q,s,hctrl,hd,hq⟩ := Tree.extract hx hb hb' ht ht' hK hscore hgap hweak hcl
  have hδ : 0 < x^2 := by positivity
  have hδ' : x^2 < r := by nlinarith
  have hd' : d ≤ (x^2)^1000 := by
    rw [← pow_mul]
    change d ≤ x^2000
    rw [show 2001 = 2000 + 1 by decide, pow_succ] at hbx
    have hu (z : ℝ) (hz : 0 < z) (hu : b ≤ z*x) : d ≤ z := by
      linarith only [hd,hu,hz,mul_lt_mul_of_pos_left hx' hz]
    have hv (m : ℕ) := hu (x^m) (pow_pos hx m)
    exact hv 2000 hbx
  have ha := hu hδ hδ' hd' hctrl
  have hsq : Real.sqrt d ≤ x^2 := by
    apply le_of_sq_le_sq _ hδ.le
    rw [Real.sq_sqrt hctrl.hb.le]
    exact hd'.trans (pow_le_pow_of_le_one hδ.le (by nlinarith) (by decide))
  have hcx := mul_lt_mul_of_pos_left hC' hx
  linarith only [hq, hcx, hctrl.floor_le, ha, hsq]

end Milton.P4
