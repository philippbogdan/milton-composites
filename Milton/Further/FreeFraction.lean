import Milton.P2.Answer

/-!
Paper A, Theorem 5' (Section 4.3). Two potentials, laminates of every fraction.

The four-rectangle cell has fraction 11/25. Both large diagonal coefficients
are M in phase 0 and M + 1 in phase 1. The reading at one of these entries
recovers the fraction to within 1/M. The other two readings are those of A.
The conclusion uses the closed convex hull of all valid trees at all fractions.
-/

noncomputable section
namespace Milton.FreeFraction

open MeasureTheory Filter Milton.Transport Milton.Planar Milton.P1
open scoped Milton.Transport Classical

/-- The same positive definite phases for the specimen and every competitor. -/
def marked (M : ℝ) (i : Bool) : X 2 2 → ℝ :=
  phase (M + if i then 1 else 0) i

/-- Entry two in the order of A, equation (4.1). -/
def probe : X 2 2 := ![![0, 1], ![0, 0]]

abbrev Power := X 2 2 → ℝ

/-- This score uses only the effective tensor and the material parameter. -/
def score (M : ℝ) (P : Power) : ℝ := P u - P v + k * (P probe - M)

def competitors (M : ℝ) : Set Power :=
  {P | ∃ T : Tree 2, T.Valid ∧ P = treePower T (marked M)}

private def err : ℝ := 1 / 10^40

private theorem big {M : ℝ} (hM : 10^40 ≤ M) : 1 ≤ M :=
  (by norm_num : (1:ℝ) ≤ 10^40).trans hM

private theorem large {M : ℝ} (hM : 10^40 ≤ M) (i : Bool) :
    1 ≤ M + if i then 1 else 0 := by
  cases i <;> simp <;> linarith only [big hM]

theorem marked_PD {M : ℝ} (hM : 10^40 ≤ M) (i : Bool) : PD (marked M i) :=
  phase_PD (large hM i) i

private theorem marked_nonneg {M : ℝ} (hM : 10^40 ≤ M) (i : Bool) (F : X 2 2) :
    0 ≤ marked M i F := phase_nonneg (large hM i) i F

private theorem k_bounds : -1 ≤ k ∧ k ≤ 0 := by
  norm_num [k, a, b, t]

private theorem control {M : ℝ} (hM : 10^40 ≤ M) (i : Bool) (F : X 2 2) :
    phase M i F ≤ marked M i F ∧ marked M i F ≤ (1+err) * phase M i F := by
  have h₀ := phase_nonneg (big hM) i F
  have h₂ := mul_nonneg (sub_nonneg.mpr hM) (add_nonneg (sq_nonneg (F 0 1)) (sq_nonneg (F 1 0)))
  have ha : 0 ≤ (F 0 0)^2 + (F 1 1)^2 + (if i then 2 * t * F 0 0 * F 1 1 else 0) := by
    cases i <;> norm_num [t] <;>
      linarith only [sq_nonneg (F 0 0), sq_nonneg (F 1 1), sq_nonneg (F 0 0 + F 1 1)]
  cases i <;> simp only [marked,phase,Bool.false_eq_true,ite_false,ite_true,err] at * <;>
    constructor <;> linarith only [h₀,ha,h₂,sq_nonneg (F 0 1),sq_nonneg (F 1 0)]

private theorem tree_control {M : ℝ} (hM : 10^40 ≤ M) {T : Tree 2} (hT : T.Valid)
    (F : X 2 2) :
    treePower T (phase M) F ≤ treePower T (marked M) F ∧
    treePower T (marked M) F ≤ (1+err) * treePower T (phase M) F := by
  have he : 0 < 1 + err := by norm_num [err]
  constructor
  · apply le_treePower
    intro g hg
    exact (treePower_le hT (phase_nonneg (big hM)) hg).trans
      (Tree.avg_mono hT fun _ => (control hM _ _).1)
  · apply (div_le_iff₀' he).mp
    apply le_treePower
    intro g hg
    apply (div_le_iff₀' he).mpr
    rw [← Tree.avg_smul]
    exact (treePower_le hT (marked_nonneg hM) hg).trans
      (Tree.avg_mono hT fun _ => (control hM _ _).2)

private theorem tree_probe {M : ℝ} (hM : 10^40 ≤ M) {T : Tree 2} (hT : T.Valid) :
    treePower T (marked M) probe ≤ M + T.frac := by
  refine (treePower_le hT (marked_nonneg hM) (T.compatible_const probe)).trans ?_
  have hx : (fun i => marked M (T.label i) probe) = (fun i => M + T.chi i) := by
    funext i
    unfold Tree.chi
    cases T.label i <;> simp [marked, phase, probe]
  rw [hx, Tree.avg_add, Tree.avg_const, Tree.avg_chi]

private theorem tree_old_v {M : ℝ} (hM : 10^40 ≤ M) {T : Tree 2} (hT : T.Valid) :
    treePower T (phase M) v ≤ 1 := by
  refine (treePower_le hT (phase_nonneg (big hM)) (T.compatible_const v)).trans ?_
  refine le_trans (Tree.avg_mono hT (b := fun _ => 1) ?_) (T.avg_const 1).le
  intro i
  cases T.label i <;> norm_num [phase,v,active,t]

private theorem tree_score {M : ℝ} (hM : 10^40 ≤ M) {T : Tree 2} (hT : T.Valid) :
    c₀ + 5/10^7*t^3 - err ≤ score M (treePower T (marked M)) := by
  have h := P2.tree_gap M (big hM) T hT
  have hu := (tree_control hM hT u).1
  have hv := (tree_control hM hT v).2
  have he := mul_le_mul_of_nonneg_left (tree_old_v hM hT) (by norm_num [err] : 0 ≤ err)
  have hp := mul_le_mul_of_nonpos_left (sub_le_iff_le_add'.mpr (tree_probe hM hT)) k_bounds.2
  unfold score
  linarith only [h,hu,hv,he,hp]

private theorem int_marked (M : ℝ) (F : X 2 2) (g : Field 2 2) :
    Integrable (fun x => marked M (tag square x) (total F g x)) :=
  tag_integrable (f := fun i x => marked M i (total F g x)) Square.measurable_s
    (fun i => int_phase _ i (total_L2 F g))

private theorem cell_marked_le {M : ℝ} (hM : 10^40 ≤ M) (F : X 2 2)
    {g : Field 2 2} (hg : Compatible g) :
    cellPower square (marked M) F ≤ energy square (marked M) F g := by
  refine csInf_le ?_ ⟨g,hg,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨w,-,rfl⟩
  exact integral_nonneg (fun _ => marked_nonneg hM _ _)

private theorem cell_control {M : ℝ} (hM : 10^40 ≤ M) (F : X 2 2) :
    cellPower square (phase M) F ≤ cellPower square (marked M) F ∧
    cellPower square (marked M) F ≤ (1+err) * cellPower square (phase M) F := by
  have he : 0 < 1 + err := by norm_num [err]
  have hz : Compatible (0 : Field 2 2) := fun _ => (G 2).zero_mem
  constructor
  · refine le_csInf ⟨_, 0, hz, rfl⟩ ?_
    rintro _ ⟨g,hg,rfl⟩
    exact (cell_primal_le (big hM) square F hg).trans
      (integral_mono (int_selected_phase Square.measurable_s M (total_L2 F g))
        (int_marked M F g) fun _ => (control hM _ _).1)
  · apply (div_le_iff₀' he).mp
    refine le_csInf ⟨_, 0, hz, rfl⟩ ?_
    rintro _ ⟨g,hg,rfl⟩
    apply (div_le_iff₀' he).mpr
    refine (cell_marked_le hM F hg).trans ?_
    unfold energy
    rw [← integral_const_mul]
    exact integral_mono (int_marked M F g)
      ((int_selected_phase Square.measurable_s M (total_L2 F g)).const_mul (1+err))
      (fun _ => (control hM _ _).2)

private theorem cell_old_u {M : ℝ} (hM : 10^40 ≤ M) :
    cellPower square (phase M) u ≤ 1 := by
  have hz : Compatible (0 : Field 2 2) := fun _ => (G 2).zero_mem
  refine (cell_primal_le (big hM) square u hz).trans ?_
  have hi : (∫ _ : T 2, (1 : ℝ)) = 1 := by simp
  refine le_trans (integral_mono_ae (int_selected_phase Square.measurable_s M
    (total_L2 u (0 : Field 2 2))) (integrable_const (1 : ℝ)) ?_) hi.le
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (T 2))] with x hx
  change phase M (tag square x) (total u (0 : Field 2 2) x) ≤ 1
  cases tag square x <;> norm_num [phase,total,u,active,a,b,t,hx]

/-- A pointwise bound for a trial whose second component has mean one.
The linear term integrates to zero on every compatible fluctuation. -/
private theorem probe_lower {M : ℝ} (hM : 10^40 ≤ M) (i : Bool) (F : X 2 2) :
    M + (if i then 1 else 0) + 2*M*(F 0 1 - 1) - err ≤ marked M i F := by
  have hp : 0 ≤ (F 0 0)^2 + (F 1 1)^2 + (if i then 2*t*F 0 0*F 1 1 else 0) := by
    cases i <;> norm_num [t] <;>
      linarith only [sq_nonneg (F 0 0), sq_nonneg (F 1 1), sq_nonneg (F 0 0 + F 1 1)]
  have hq := mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg (F 0 1 - 1))
  have hr := mul_nonneg (by linarith only [big hM] : 0 ≤ M) (sq_nonneg (F 1 0))
  cases i <;> simp only [marked,phase,Bool.false_eq_true,ite_false,ite_true,err] at * <;>
    linarith only [hp,hq,hr,sq_nonneg (F 0 1 - 1),sq_nonneg (F 1 0),
      sq_nonneg (F 0 1 - 1 + 1/(10:ℝ)^40)]

private theorem cell_probe {M : ℝ} (hM : 10^40 ≤ M) :
    M + f₀ - err ≤ cellPower square (marked M) probe := by
  have hz : Compatible (0 : Field 2 2) := fun _ => (G 2).zero_mem
  refine le_csInf ⟨_, 0, hz, rfl⟩ ?_
  rintro _ ⟨g,hg,rfl⟩
  have hx := (Lp.memLp Square.chi).integrable (by norm_num)
  have hy := ((Lp.memLp (g 0 1)).integrable (by norm_num)).const_mul (2*M)
  have hc : Integrable (fun _ : T 2 => M) := integrable_const _
  have hcx : Integrable (fun x : T 2 => M + Square.chi x) := hc.add hx
  have hall : Integrable (fun x : T 2 => M + Square.chi x + 2*M*(g 0 1 x)) := hcx.add hy
  have hi : (∫ x : T 2, M + Square.chi x + 2*M*(g 0 1 x) - err) = M + f₀ - err := by
    rw [integral_sub hall (integrable_const err), integral_add hcx hy,
      integral_add hc hx, integral_const_mul, Square.integral_chi, gradient_integral (hg 0)]
    simp [f₀]
  rw [← hi]
  refine integral_mono_ae (((hc.add hx).add hy).sub (integrable_const err))
    (int_marked M probe g) ?_
  filter_upwards [Square.coe_chi] with x hχ
  have h := probe_lower hM (tag square x) (total probe g x)
  have he : Square.chi x = (if tag square x then (1 : ℝ) else 0) := by
    rw [hχ]
    by_cases hm : x ∈ square <;> simp [Square.s,tag,hm]
  change M + Square.chi x + 2*M*(g 0 1 x) - err ≤
    marked M (tag square x) (total probe g x)
  have hi : total probe g x 0 1 - 1 = g 0 1 x := by simp [total,probe]
  rw [hi, ← he] at h
  exact h

private theorem cell_score {M : ℝ} (hM : 10^40 ≤ M)
    (hc : cellPower square (phase M) u - cellPower square (phase M) v + k*f₀ <
      c₀ + 1/10^7*t^3) :
    score M (cellPower square (marked M)) ≤ c₀ + 1/10^7*t^3 + 2*err := by
  have hu := (cell_control hM u).2
  have hv := (cell_control hM v).1
  have he := mul_le_mul_of_nonneg_left (cell_old_u hM) (by norm_num [err] : 0 ≤ err)
  have hk := mul_le_mul_of_nonneg_right k_bounds.1 (by norm_num [err] : 0 ≤ err)
  have hp := mul_le_mul_of_nonpos_left (cell_probe hM) k_bounds.2
  unfold score
  linarith only [hc,hu,hv,he,hk,hp]

/-- The half-space depends on three powers of a single material pair. -/
theorem hull_score {M : ℝ} (hM : 10^40 ≤ M) {P : Power}
    (hP : P ∈ closure (convexHull ℝ (competitors M))) :
    c₀ + 5/10^7*t^3 - err ≤ score M P := by
  let B := c₀ + 5/10^7*t^3 - err
  let S := {p : Power | B ≤ score M p}
  have hc : IsClosed S := by
    apply isClosed_le continuous_const
    exact ((continuous_apply u).sub (continuous_apply v)).add
      (continuous_const.mul ((continuous_apply probe).sub continuous_const))
  have hv : Convex ℝ S := by
    intro x hx y hy α β hα hβ he
    change B ≤ x u - x v + k * (x probe - M) at hx
    change B ≤ y u - y v + k * (y probe - M) at hy
    change B ≤ (α*x u + β*y u) - (α*x v + β*y v) + k*(α*x probe + β*y probe - M)
    linarith only [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ,
      congrArg (fun r => r*(B+k*M)) he]
  have hs : competitors M ⊆ S := by
    rintro _ ⟨T,hT,rfl⟩
    exact tree_score hM hT
  exact closure_minimal (convexHull_min hs hv) hc hP

/-- The specimen fraction is fixed. The competing trees have no fraction
condition. The bound for the cell is the one behind `Milton.P1.answer`, which holds
for all large M, so no numerical threshold for M is named. -/
theorem free_fraction :
    MeasurableSet square ∧ volume.real square = 11/25 ∧
    ∀ᶠ M : ℝ in atTop, (∀ i, PD (marked M i)) ∧
      (∀ P ∈ closure (convexHull ℝ (competitors M)),
       score M (cellPower square (marked M)) + 3/10^31 ≤ score M P) ∧
      cellPower square (marked M) ∉ closure (convexHull ℝ (competitors M)) := by
  refine ⟨Square.measurable_s, Square.volume_s, ?_⟩
  filter_upwards [eventually_ge_atTop ((10 : ℝ)^40), paired_bounds] with M hM hpair
  have ht := cell_score hM hpair.2.2
  have sep : ∀ P ∈ closure (convexHull ℝ (competitors M)),
      score M (cellPower square (marked M)) + 3/10^31 ≤ score M P := by
    intro P hP
    have hn : (1:ℝ)/10^7*t^3 + 3*err + 3/10^31 ≤ 5/10^7*t^3 := by norm_num [t,err]
    linarith only [ht, hull_score hM hP, hn]
  refine ⟨marked_PD hM,sep,?_⟩
  intro hin
  have h := sep _ hin
  linarith only [h]

end Milton.FreeFraction
