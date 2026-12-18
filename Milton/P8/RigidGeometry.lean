import Milton.P8.RigidSpecs
import Milton.P8.RigidBodies
import Mathlib.Tactic.Module

/-!
The unit rigid step consists of two thick arms and, on each of two
parallel short bars, a family of compact convex sectors around each
endpoint. The sectors meet on a segment in three dimensions. All pieces
admit exact formulas on their interiors and have null boundary.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped NNReal

variable {d : ℕ} {q x y ξ : X d} {β a b t u v w : ℝ}

theorem mixed_abs (ha : 0 ≤ a) (hb : 0 ≤ b) (t u : ℝ) :
    |a*t+b*u| ≤ a*|t|+b*|u| := by
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*t) (b*u)

theorem mixed_abs_bound {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (ht : |t| ≤ c) (hu : |u| ≤ c) : |a*t+b*u| ≤ c := by
  refine (mixed_abs ha hb _ _).trans ?_
  calc
    _ ≤ a*c+b*c := add_le_add (mul_le_mul_of_nonneg_left ht ha)
      (mul_le_mul_of_nonneg_left hu hb)
    _ = _ := by rw [← add_mul, hs, one_mul]

theorem On.mix (h : On t u) (k : On v w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    On (a*t+b*v) (a*u+b*w) := by
  constructor
  · refine (mixed_abs ha hb _ _).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left h.1 ha)
      (mul_le_mul_of_nonneg_left k.1 hb)).trans_eq (by ring)
  · refine (mixed_abs ha hb _ _).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left h.2 ha)
      (mul_le_mul_of_nonneg_left k.2 hb)).trans_eq (by ring)

theorem Off.mix (h : Off t u) (k : Off v w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Off (a*t+b*v) (a*u+b*w) := by
  unfold Off at *
  rw [show a*t+b*v+(a*u+b*w) = a*(t+u)+b*(v+w) by ring]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h) (mul_nonpos_of_nonneg_of_nonpos hb k)

def Thin (q : X d) (s : Set (X d)) : Prop :=
  ∀ x ∈ s, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ‖x - a • q‖ ≤ 1/100

theorem Thin.bound {s : Set (X d)} (h : Thin q s) (hq : ‖q‖ ≤ 1) (hx : x ∈ s) : ‖x‖ ≤ 2 := by
  obtain ⟨t,ht,hu,he⟩ := h x hx
  have hm : ‖t • q‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hq).trans hu
  calc
    _ = ‖x - t • q + t • q‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem Thin.compact {s : Set (X d)} (h : Thin q s) (hq : ‖q‖ ≤ 1) (hc : IsClosed s) :
    IsCompact s := by
  apply (isCompact_closedBall (0 : X d) 2).of_isClosed_subset hc
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using h.bound hq hx

namespace Specs
variable (P : Specs d)

def branch (I : Finset (Fin d)) (i : Fin d) (t y : ℝ) : Prop :=
  if i ∈ I then On t y else Off t y

def sector (ξ : X d) (β : ℝ) (I : Finset (Fin d)) : Set (X d) :=
  {x | |P.time x - β| ≤ 20 ∧ (∀ i, |P.side ξ x i| ≤ 1) ∧
    ∀ i, i ≠ P.j → branch I i (P.time x - β) (P.side ξ x i)}

def arm (a b : ℝ) : Set (X d) :=
  {x | a ≤ x P.j ∧ x P.j ≤ b ∧ ‖P.transverse x‖ ≤ 1/1000}

def left : Set (X d) := P.arm (-1/1000) (1/2-24*P.r)
def right : Set (X d) := P.arm (1/2+24*P.r) (1+1/1000)

theorem time_cont : Continuous P.time := by unfold time; fun_prop

theorem side_cont (ξ : X d) (i : Fin d) : Continuous (fun x => P.side ξ x i) := by
  unfold side raw
  fun_prop

theorem transverse_cont : Continuous P.transverse := by unfold transverse; fun_prop

theorem sector_closed (ξ : X d) (β : ℝ) (I : Finset (Fin d)) :
    IsClosed (P.sector ξ β I) := by
  unfold sector
  refine IsClosed.and (isClosed_le (P.time_cont.sub continuous_const).abs continuous_const)
    (IsClosed.and ?_ ?_)
  · rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (P.side_cont ξ i).abs continuous_const
  · rw [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    have h := P.time_cont.sub (continuous_const (y := β))
    have hg := P.side_cont ξ i
    by_cases hi : i ∈ I
    · simp only [branch,hi,ite_true,On]
      exact (isClosed_le h.abs (continuous_const.mul (h.add hg))).and
        (isClosed_le hg.abs (continuous_const.mul (h.add hg)))
    · simp only [branch,hi,ite_false,Off]
      exact isClosed_le (h.add hg) continuous_const

end Specs

namespace Specs
variable (P : Specs d) {I : Finset (Fin d)}

theorem time_mix (x y : X d) (β : ℝ) (hs : a+b=1) :
    P.time (a • x + b • y) - β = a*(P.time x-β)+b*(P.time y-β) := by
  simp only [time,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [P.radiusPos.ne']
  rw [show b = 1-a by linarith]
  ring

theorem side_mix (ξ x y : X d) (i : Fin d) (hs : a+b=1) :
    P.side ξ (a • x + b • y) i = a * P.side ξ x i + b * P.side ξ y i := by
  simp only [side,raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [P.radiusPos.ne']
  rw [show b = 1-a by linarith]
  ring

theorem sector_convex (ξ : X d) (β : ℝ) (I : Finset (Fin d)) :
    Convex ℝ (P.sector ξ β I) := by
  intro x hx y hy a b ha hb hs
  refine ⟨?_,?_,?_⟩
  · rw [P.time_mix x y β hs]
    exact mixed_abs_bound ha hb hs hx.1 hy.1
  · intro i
    rw [P.side_mix ξ x y i hs]
    exact mixed_abs_bound ha hb hs (hx.2.1 i) (hy.2.1 i)
  · intro i hi
    rw [P.time_mix x y β hs,P.side_mix ξ x y i hs]
    have h₁ := hx.2.2 i hi
    have h₂ := hy.2.2 i hi
    by_cases h : i ∈ I
    · simp only [branch,h,ite_true] at h₁ h₂ ⊢
      exact h₁.mix h₂ ha hb
    · simp only [branch,h,ite_false] at h₁ h₂ ⊢
      exact h₁.mix h₂ ha hb

theorem sector_time (hβ : Beta β) (hx : x ∈ P.sector ξ β I) :
    |P.time x| ≤ 36 := by
  have ht := abs_le.mp hx.1
  rw [abs_le]
  rcases hβ with rfl | rfl <;> constructor <;> linarith

theorem sector_thin (hξ : P.Offset ξ) (hβ : Beta β) (I : Finset (Fin d)) :
    Thin P.q (P.sector ξ β I) := by
  intro x hx
  have ht := P.sector_time hβ hx
  have h := P.central_bound ht
  exact P.strip_thin (P.transverse_bound hξ ht hx.2.1).le (by linarith) (by linarith)

theorem arm_convex (a b : ℝ) : Convex ℝ (P.arm a b) := by
  intro x hx y hy t u ht hu hs
  refine ⟨?_,?_,?_⟩
  · calc
      a = t*a + u*a := by rw [← add_mul,hs,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ht) (mul_le_mul_of_nonneg_left hy.1 hu)
  · calc
      _ ≤ t*b + u*b := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ht)
        (mul_le_mul_of_nonneg_left hy.2.1 hu)
      _ = _ := by rw [← add_mul,hs,one_mul]
  · have he : P.transverse (t • x + u • y) = t • P.transverse x + u • P.transverse y := by
      simp only [transverse,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_sub,add_smul,mul_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hu]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ht)
      (mul_le_mul_of_nonneg_left hy.2.2 hu)).trans_eq (by rw [← add_mul,hs,one_mul])

theorem arm_closed (a b : ℝ) : IsClosed (P.arm a b) :=
  (isClosed_le continuous_const (continuous_apply P.j)).and
    ((isClosed_le (continuous_apply P.j) continuous_const).and
      (isClosed_le P.transverse_cont.norm continuous_const))

theorem arm_inside (ha : a < x P.j) (hb : x P.j < b)
    (ht : ‖P.transverse x‖ < 1/1000) : x ∈ interior (P.arm a b) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply P.j).continuousAt.eventually (lt_mem_nhds ha),
    (continuous_apply P.j).continuousAt.eventually (gt_mem_nhds hb),
    P.transverse_cont.norm.continuousAt.eventually (gt_mem_nhds ht)]
      with y hy hz hw using ⟨le_of_lt hy,le_of_lt hz,le_of_lt hw⟩

theorem left_inside : (0 : X d) ∈ interior P.left := by
  apply P.arm_inside
  · norm_num
  · simp only [Pi.zero_apply]; linarith [P.radiusSmall]
  · norm_num [transverse]

theorem right_inside : P.q ∈ interior P.right := by
  apply P.arm_inside
  · rw [P.stepAx]; linarith [P.radiusSmall]
  · rw [P.stepAx]; norm_num
  · norm_num [transverse,P.stepAx]

theorem left_thin : Thin P.q P.left := by
  intro x hx
  exact P.strip_thin hx.2.2 hx.1 (by linarith [hx.2.1,P.radiusPos])

theorem right_thin : Thin P.q P.right := by
  intro x hx
  exact P.strip_thin hx.2.2 (by linarith [hx.1,P.radiusPos]) hx.2.1

theorem left_body : Body P.left :=
  ⟨P.left_thin.compact P.stepNorm (P.arm_closed _ _),P.arm_convex _ _,⟨0,P.left_inside⟩⟩

theorem right_body : Body P.right :=
  ⟨P.right_thin.compact P.stepNorm (P.arm_closed _ _),P.arm_convex _ _,⟨P.q,P.right_inside⟩⟩

end Specs

namespace Specs
variable (P : Specs d) {I : Finset (Fin d)}

def strictBranch (I : Finset (Fin d)) (i : Fin d) (t y : ℝ) : Prop :=
  if i ∈ I then |t| < 2*(t+y) ∧ |y| < 2*(t+y) else t+y < 0

theorem branch_eventually {i : Fin d} {f g : X d → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hs : strictBranch I i (f x) (g x)) :
    ∀ᶠ y in 𝓝 x, branch I i (f y) (g y) := by
  have hc : Continuous (fun y => 2 * (f y + g y)) := continuous_const.mul (hf.add hg)
  by_cases hi : i ∈ I
  · simp only [branch,strictBranch,hi,ite_true] at hs ⊢
    filter_upwards [(isOpen_lt hf.abs hc).mem_nhds hs.1,
      (isOpen_lt hg.abs hc).mem_nhds hs.2] with y h₁ h₂ using ⟨le_of_lt h₁,le_of_lt h₂⟩
  · simp only [branch,strictBranch,hi,ite_false] at hs ⊢
    filter_upwards [(hf.add hg).continuousAt.eventually (gt_mem_nhds hs)]
      with y hy using le_of_lt hy

theorem sector_inside (hξ : P.Offset ξ) (hy : y P.j = 0) (ht : |t-β| < 20)
    (hy' : ∀ i, |y i| < 1)
    (hs : ∀ i, i ≠ P.j → strictBranch I i (t-β) (y i)) :
    P.localPt ξ t y ∈ interior (P.sector ξ β I) := by
  let p := P.localPt ξ t y
  have h₁ : |P.time p - β| < 20 := by rw [P.localPt_time hξ t hy]; exact ht
  have h₂ (i : Fin d) : |P.side ξ p i| < 1 := by rw [P.localPt_side hξ t hy]; exact hy' i
  have h₃ (i : Fin d) : ∀ᶠ z in 𝓝 p, i ≠ P.j →
      branch I i (P.time z-β) (P.side ξ z i) := by
    by_cases hi : i = P.j
    · exact Eventually.of_forall fun _ h => False.elim (h hi)
    have hj := branch_eventually (x := p) (I := I) (i := i)
      (P.time_cont.sub (continuous_const (y := β))) (P.side_cont ξ i)
    have hh : strictBranch I i (P.time p-β) (P.side ξ p i) := by
      rw [P.localPt_time hξ t hy,P.localPt_side hξ t hy]
      exact hs i hi
    exact (hj hh).mono fun _ hk _ => hk
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(P.time_cont.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds h₁),
    eventually_all.mpr fun i => (P.side_cont ξ i).abs.continuousAt.eventually (gt_mem_nhds (h₂ i)),
    eventually_all.mpr h₃] with z hu hv hw using ⟨le_of_lt hu,fun i => le_of_lt (hv i),hw⟩

theorem sector_thick (hξ : P.Offset ξ) (β : ℝ) (I : Finset (Fin d)) :
    (interior (P.sector ξ β I)).Nonempty := by
  let y : X d := fun i => if i = P.j then 0 else if i ∈ I then 1/2 else -(1/2)
  have hy : y P.j = 0 := by simp [y]
  refine ⟨P.localPt ξ β y,P.sector_inside hξ hy (by norm_num) ?_ ?_⟩
  · intro i
    simp only [y]
    split_ifs <;> norm_num
  · intro i hi
    by_cases h : i ∈ I <;> norm_num [y,strictBranch,hi,h]

theorem sector_body (hξ : P.Offset ξ) (hβ : Beta β) (I : Finset (Fin d)) :
    Body (P.sector ξ β I) :=
  ⟨(P.sector_thin hξ hβ I).compact P.stepNorm (P.sector_closed _ _ _),
    P.sector_convex _ _ _,P.sector_thick hξ _ _⟩

end Specs

namespace Specs
variable (P : Specs d)

abbrev PieceId (d : ℕ) := Bool ⊕ (Bool × Bool × Finset (Fin d))

def offIndex (a : Bool) : X d := if a then P.eta else 0
def endIndex (a : Bool) : ℝ := if a then 16 else -16

theorem offIndex_ok (a : Bool) : P.Offset (P.offIndex a) := by
  cases a <;> simp [Offset,offIndex]

theorem endIndex_ok (a : Bool) : Beta (endIndex a) := by
  cases a <;> simp [Beta,endIndex]

def piece : PieceId d → Set (X d)
  | .inl false => P.left
  | .inl true => P.right
  | .inr (a,e,I) => P.sector (P.offIndex a) (endIndex e) I

def support : Set (X d) := ⋃ i, P.piece i

theorem left_sub : P.left ⊆ P.support := subset_iUnion P.piece (.inl false)
theorem right_sub : P.right ⊆ P.support := subset_iUnion P.piece (.inl true)

theorem sector_sub (hξ : P.Offset ξ) (hβ : Beta β) (I : Finset (Fin d)) :
    P.sector ξ β I ⊆ P.support := by
  obtain ⟨a,rfl⟩ : ∃ a, ξ = P.offIndex a := by
    rcases hξ with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨e,rfl⟩ : ∃ e, β = endIndex e := by
    rcases hβ with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  exact subset_iUnion P.piece (.inr (a,e,I))

theorem piece_body (i : PieceId d) : Body (P.piece i) := by
  rcases i with (_|_) | ⟨a,e,I⟩
  · exact P.left_body
  · exact P.right_body
  · exact P.sector_body (P.offIndex_ok a) (endIndex_ok e) I

theorem piece_thin (i : PieceId d) : Thin P.q (P.piece i) := by
  rcases i with (_|_) | ⟨a,e,I⟩
  · exact P.left_thin
  · exact P.right_thin
  · exact P.sector_thin (P.offIndex_ok a) (endIndex_ok e) I

theorem support_thin : Thin P.q P.support := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact P.piece_thin i x hi

theorem support_compact : IsCompact P.support :=
  isCompact_iUnion fun i => (P.piece_body i).compact

theorem support_regular : volume (frontier P.support) = 0 :=
  regular_iUnion_of_closed P.support_compact.isClosed fun i => (P.piece_body i).regular

end Specs

end Milton.P8.Rigid
