import Milton.P9.PlanarSquare
import Milton.P9.PlanarProfile

/-! Paste a pair of local face corrections across the boundary of a
square. The only compatibility test uses the two expressions near
each vertex. The corrected potential is exactly the given formula
in the inner strip and vanishes near the core. -/

noncomputable section
namespace Milton.P9.Planar.Size
open Milton.Elastic Milton.P8 Set Filter Topology
open scoped ContDiff

abbrev Chart := I → Pt → ℝ

variable (g : Size)

def gate (s : ℝ) :=
  Real.smoothTransition ((g.w+s)/(4*g.a)) * Real.smoothTransition ((g.w-s)/(4*g.a))

theorem gate_smooth : ContDiff ℝ ∞ g.gate :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem gate_one {s : ℝ} (h : |s| ≤ 12*g.a) : g.gate s = 1 := by
  have ha : 0 < 4*g.a := mul_pos (by norm_num) g.pos
  rw [abs_le] at h
  unfold gate w
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith)),one_mul]

theorem gate_zero {s : ℝ} (h : g.w ≤ |s|) : g.gate s = 0 := by
  have ha : 0 < 4*g.a := mul_pos (by norm_num) g.pos
  unfold gate
  rcases le_abs.mp h with hh|hh
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) ha.le),mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : g.w+s ≤ 0) ha.le),zero_mul]

theorem gate_inside {s : ℝ} (h : g.gate s ≠ 0) : |s| < g.w :=
  lt_of_not_ge fun ht => h (g.gate_zero ht)

def move (i : I) (k : Bool) (x : Pt) := x - if k then g.period i else 0

@[simp] theorem move_no (i : I) (x : Pt) : g.move i false x = x := by simp [move]
@[simp] theorem move_yes (i : I) (x : Pt) : g.move i true x = x-g.period i := by simp [move]
@[simp] theorem move_tr (i : I) (k : Bool) (x : Pt) : g.move i k x (perp i) = x (perp i) := by
  cases k <;> simp [period]
@[simp] theorem move_ax (i : I) (k : Bool) (x : Pt) :
    g.move i k x i = x i - if k then g.M else 0 := by
  cases k <;> simp [period]

theorem moves_commute (i j : I) (k l : Bool) (x : Pt) :
    g.move i k (g.move j l x) = g.move j l (g.move i k x) := by
  unfold move
  abel

def Corners (G : Chart) (Z : Pt → ℝ) : Prop :=
  ∀ (i : I) (k : Bool) (x : Pt), |x i| ≤ g.w → |g.move (perp i) k x (perp i)| ≤ g.w →
    G i x = Z (g.move (perp i) k x)

def wt (i : I) (k : Bool) (x : Pt) := g.gate (g.move i k x i)

def total (i : I) (x : Pt) := g.wt i false x + g.wt i true x
def part (G : Chart) (i : I) (x : Pt) :=
  g.wt i false x * G i x + g.wt i true x * G i (x-g.period i)

def paste (G : Chart) (x : Pt) := g.part G 0 x + (1-g.total 0 x)*g.part G 1 x

theorem paste_smooth {G : Chart} (hs : ∀ i, ContDiff ℝ ∞ (G i)) :
    ContDiff ℝ ∞ (g.paste G) := by
  have hw (i k) : ContDiff ℝ ∞ (g.wt i k) := by
    unfold wt move
    exact g.gate_smooth.comp (show ContDiff ℝ ∞ (fun x : Pt =>
      (x - if k then g.period i else 0) i) by fun_prop)
  have ht i : ContDiff ℝ ∞ (g.total i) := (hw _ _).add (hw _ _)
  have hp i : ContDiff ℝ ∞ (g.part G i) := ((hw _ _).mul (hs _)).add
    ((hw _ _).mul ((hs _).comp (contDiff_id.sub contDiff_const)))
  exact (hp _).add ((contDiff_const.sub (ht _)).mul (hp _))

variable {g} {G : Chart} {Z : Pt → ℝ}

theorem Corners.term (h : g.Corners G Z) (i : I) (k l : Bool) (x : Pt) :
    g.wt i k x * G i (g.move i k x) * g.wt (perp i) l x =
    g.wt (perp i) l x * G (perp i) (g.move (perp i) l x) * g.wt i k x := by
  by_cases ha : g.wt i k x = 0
  · simp [ha]
  by_cases hb : g.wt (perp i) l x = 0
  · simp [hb]
  have hi := (g.gate_inside ha).le
  have hj := (g.gate_inside hb).le
  have he := h i l (g.move i k x) hi (by simpa only [move_ax,move_tr] using hj)
  have ha' : g.move (perp i) l x i = x i := by
    simpa only [perp_perp] using g.move_tr (perp i) l x
  have hf := h (perp i) k (g.move (perp i) l x) hj (by
    rw [perp_perp,move_ax,ha']
    rwa [move_ax] at hi)
  rw [he,hf,perp_perp,moves_commute]
  ring

theorem Corners.paste_axis (h : g.Corners G Z) (i : I) (x : Pt) :
    g.paste G x = g.part G i x + (1-g.total i x)*g.part G (perp i) x := by
  fin_cases i
  · rfl
  · have he (k l : Bool) := h.term 0 k l x
    have h₁ := he false false
    have h₂ := he false true
    have h₃ := he true false
    have h₄ := he true true
    simp only [move_yes,move_no,perp_zero] at h₁ h₂ h₃ h₄
    simp only [paste,part,total,perp_one,Fin.isValue,Fin.mk_one]
    linarith only [h₁,h₂,h₃,h₄]

theorem Corners.front (h : g.Corners G Z) (i : I) {x : Pt} (hx : |x i| ≤ 12*g.a) :
    g.paste G x = G i x := by
  have he : g.w ≤ |x i-g.M| := by
    rw [abs_le] at hx
    unfold w
    linarith [neg_le_abs (x i-g.M),g.tiny,g.two]
  rw [h.paste_axis i]
  simp [part,total,wt,period,g.gate_one hx,g.gate_zero he]

theorem Corners.back (h : g.Corners G Z) (i : I) {x : Pt} (hx : |x i-g.M| ≤ 12*g.a) :
    g.paste G x = G i (x-g.period i) := by
  have he : g.w ≤ |x i| := by
    rw [abs_le] at hx
    unfold w
    linarith [le_abs_self (x i),g.tiny,g.two]
  rw [h.paste_axis i]
  simp [part,total,wt,period,g.gate_one hx,g.gate_zero he]

theorem Corners.joins (h : g.Corners G Z) : g.Joins (g.paste G) := by
  intro i x hx y hy he hl
  have h₁ := mem_square.mp hx i
  have h₂ := mem_square.mp hy i
  have hi : |x i| ≤ 12*g.a := by rw [abs_le]; constructor <;> linarith [g.pos]
  have hj : |y i-g.M| ≤ 12*g.a := by rw [hl,add_sub_cancel_right]; exact hi
  have hm : y-g.period i = x := by apply xy_ext i <;> simp [period,he,hl]
  rw [h.front _ hi,h.back _ hj,hm]

theorem Corners.local_eq (h : g.Corners G Z) (i : I) {x : Pt} (hx : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Ioo (-g.a) (g.M+g.a)) :
    g.extend (g.paste G) x = G i x := by
  rcases le_total 0 (x i) with h₀|h₀
  · have ho : x ∈ g.outer := by
      apply mem_square.mpr
      intro j
      rcases dir_cases i j with h'|h' <;> rw [h']
      · rw [abs_lt] at hx
        constructor <;> linarith [g.tiny,g.pos,g.two]
      · exact ht
    rw [h.joins.extend_eq ho,h.front _ hx.le]
  · have ho : x+g.period i ∈ g.outer := by
      apply mem_square.mpr
      intro j
      rcases dir_cases i j with h'|h' <;> rw [h']
      · simp only [Pi.add_apply,period,xy_ax]
        rw [abs_lt] at hx
        constructor <;> linarith [g.tiny,g.pos,g.two]
      · simpa [period] using ht
    have he : g.extend (g.paste G) (x+g.period i) = g.extend (g.paste G) x := by
      rw [period_eq]
      exact g.extend_periodic (g.paste G) _ _
    rw [← he,h.joins.extend_eq ho,h.back i (by simpa [period] using hx.le),add_sub_cancel_right]

theorem Corners.face (h : g.Corners G Z) (i : I) {x : Pt} (hx : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) :
    g.extend (g.paste G) =ᶠ[𝓝 x] G i := by
  have ho : x (perp i) ∈ Ioo (-g.a) (g.M+g.a) :=
    ⟨by linarith [ht.1,g.pos],by linarith [ht.2,g.pos]⟩
  filter_upwards [((continuous_apply i).abs.tendsto x).eventually (gt_mem_nhds hx),
    ((continuous_apply (perp i)).tendsto x).eventually (isOpen_Ioo.mem_nhds ho)] with z hz h'
  exact h.local_eq i hz h'

theorem Corners.core_zero (h : g.Corners G Z) {x : Pt} (hx : x ∈ g.core) :
    g.extend (g.paste G) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [g.open_core.mem_nhds hx] with y hy
  have ho : y ∈ g.outer := g.box_sub (by
    intro i
    have ha := mem_square.mp (g.openPeriod_eq ▸ g.core_inside hy) i
    exact ⟨ha.1.le,ha.2.le⟩)
  rw [h.joins.extend_eq ho]
  have hw (i : I) (k : Bool) : g.wt i k y = 0 := by
    have ha := mem_square.mp hy i
    apply g.gate_zero
    rw [move_ax]
    cases k
    · simp only [Bool.false_eq_true,↓reduceIte,sub_zero]
      exact ha.1.le.trans (le_abs_self _)
    · simp only [↓reduceIte]
      linarith [neg_le_abs (y i-g.M)]
  simp [paste,part,hw]

end Milton.P9.Planar.Size
