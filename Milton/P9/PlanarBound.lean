import Milton.P9.PlanarUniform
import Milton.P9.PlanarExtend

/-! A uniform bound for the pasted potential follows from one bound on
the two faces of the square. The constant only uses the fixed width
and is independent of the number of tiles. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P8 Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

theorem Scalar.shift_bound {F : ℝ → ℝ} (h : Scalar F univ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : I) (c : ℝ) (x : Pt), Jet C (fun y => F (y i - c)) x := by
  obtain ⟨C,hC,h₀⟩ := h.bound
  refine ⟨C+C*1+(C*1+C*1*1),by linarith,fun i c x => ?_⟩
  have he : (fun y : Pt => F (y i-c)) = fun y => F (linearArg i 1 0 (-c) y) := by
    simp [linearArg,sub_eq_add_neg]
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := h₀ (linearArg i 1 0 (-c) x) (mem_univ _)
  obtain ⟨ha,hb⟩ := linearArg_derivatives i (-c) x (by norm_num : |(1:ℝ)| ≤ 1)
    (by norm_num : |(0:ℝ)| ≤ 1)
  exact Jet.comp h.sm hC h₁ h₂ h₃ (linearArg_smooth _ _ _ _) le_rfl ha hb

theorem Jet.norm_airy {B : ℝ} {f : Pt → ℝ} {x : Pt} (h : Jet B f x) :
    ‖airy f x‖ ≤ 2*B := by
  have hs (i j : I) : ((airy f x).val (i,j))^2 ≤ B^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    fin_cases i <;> fin_cases j <;> simp [airy] <;> exact h.second _ _
  have he : ‖airy f x‖^2 ≤ (2*B)^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_sum]
    simp only [Fin.sum_univ_two]
    linarith [hs 0 0,hs 0 1,hs 1 0,hs 1 1]
  nlinarith [h.pos]

namespace Size

def ChartBound (g : Size) (G : Chart) (B : ℝ) : Prop :=
  ∀ (i : I) (x : Pt), |x i| ≤ g.w → x (perp i) ∈ Icc 0 g.M → Jet B (G i) x

theorem uniform_weight (s : Size) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ g : Size, g.a = s.a →
      ∀ (i : I) (k : Bool) (x : Pt), Jet A (g.wt i k) x := by
  have hs : Scalar s.gate univ := Scalar.tails (l := -s.w) (r := s.w)
    s.gate_smooth (fun t ht => s.gate_zero (by linarith [neg_le_abs t]))
    (fun t ht => s.gate_zero (ht.trans (le_abs_self _))) (by norm_num)
  obtain ⟨A,hA,h⟩ := hs.shift_bound
  refine ⟨A,hA,fun g hg i k x => ?_⟩
  have he : g.gate = s.gate := by unfold gate w; rw [hg]
  rw [show g.wt i k = fun y => s.gate (y i - if k then g.M else 0) by
    funext y; rw [wt,move_ax,he]]
  exact h _ _ _

variable {g : Size} {G : Chart} {Z : Pt → ℝ} {A B : ℝ}

theorem ChartBound.term (hb : g.ChartBound G B) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    (hB : 1 ≤ B) {x : Pt} (hx : x ∈ g.box) (i : I) (k : Bool)
    (hw : Jet A (g.wt i k) x) :
    Jet (4*(A*B)) (fun y => g.wt i k y * G i (g.move i k y)) x := by
  by_cases he : |g.move i k x i| ≤ g.w
  · have hj := hb i _ he (by rw [move_tr]; exact hx _)
    exact hw.mul (Jet.translate (a := if k then g.period i else 0) hj)
  have ht := lt_of_not_ge he
  have ha : 1 ≤ 4*(A*B) := by nlinarith [hw.one]
  have hm : ContDiff ℝ ∞ (g.move i k) := contDiff_id.sub contDiff_const
  refine (Jet.constant ha (by norm_num; linarith : |(0:ℝ)| ≤ 4*(A*B)) x).congr
    (hw.sm.mul ((hs _).comp hm)) ?_
  have hc : Continuous (fun y => |g.move i k y i|) :=
    ((continuous_apply i).comp hm.continuous).abs
  filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds ht)] with z hz
  rw [wt,g.gate_zero hz.le,zero_mul]

theorem ChartBound.half (hb : g.ChartBound G B) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    (hB : 1 ≤ B) (hw : ∀ i k x, Jet A (g.wt i k) x) {x : Pt} (hx : x ∈ g.box)
    (i : I) : Jet (4*(A*B)+4*(A*B)) (g.part G i) x := by
  have h₁ := hb.term hs hB hx i false (hw _ _ _)
  have h₂ := hb.term hs hB hx i true (hw _ _ _)
  unfold part
  simpa only [move_no,move_yes] using h₁.add h₂

theorem uniform_paste (s : Size) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : Size, g.a = s.a →
      ∀ G : Chart, (∀ i, ContDiff ℝ ∞ (G i)) → g.ChartBound G B →
      ∀ x ∈ g.box, Jet C (g.paste G) x := by
  obtain ⟨A,hA,hw⟩ := uniform_weight s
  let H := 4*(A*B)+4*(A*B)
  have hH : 1 ≤ H := by unfold H; nlinarith
  refine ⟨H+4*((1+(A+A))*H),by nlinarith,fun g hg G hs hb x hx => ?_⟩
  have h₀ := (hw g hg 0 false x).add (hw g hg 0 true x)
  have h₁ := (Jet.constant le_rfl (by simp : |(1:ℝ)| ≤ 1) x).sub h₀
  exact (hb.half hs hB (hw g hg) hx 0).add (h₁.mul (hb.half hs hB (hw g hg) hx 1))

def field (g : Size) (H : V 2) (G : Chart) : Field 2 :=
  fun x => H + airy (g.extend (g.paste G)) x

theorem Corners.sm (h : g.Corners G Z) (hs : ∀ i, ContDiff ℝ ∞ (G i)) :
    ContDiff ℝ ∞ (g.extend (g.paste G)) :=
  h.joins.smooth (g.paste_smooth hs)

theorem Corners.per (h : g.Corners G Z) (hs : ∀ i, ContDiff ℝ ∞ (G i)) (H : V 2) :
    periodic g.L (g.field H G) :=
  fun n x => congrArg (H + ·)
    (airy_periodic (h.sm hs) (g.extend_periodic _) n x)

theorem uniform_field (s : Size) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : Size, g.a = s.a →
      ∀ (H : V 2) (G : Chart) (Z : Pt → ℝ),
      ‖H‖ ≤ 1 → (∀ i, ContDiff ℝ ∞ (G i)) → g.ChartBound G B → g.Corners G Z →
      ∀ x, ‖g.field H G x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_paste s hB
  refine ⟨1+2*C,by linarith,fun g hg H G Z hH hs hb hc x => ?_⟩
  obtain ⟨n,hn⟩ := wrap_translate g.L x
  rw [← hc.per hs H n x,hn,field,airy_local (hc.joins.germ (g.box_sub (g.wrap_mem x)))]
  exact (norm_add_le _ _).trans
    (add_le_add hH (h g hg G hs hb _ (g.wrap_mem x)).norm_airy)

end Size
end Milton.P9.Planar
