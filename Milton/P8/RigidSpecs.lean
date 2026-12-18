import Milton.P8.RigidGate
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
Unit-step parameters. All distances used for separation below are in
the supremum norm of lattice coordinates. The transverse offsets may
coincide in the purely axial special case.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped NNReal

variable {d : ℕ} {q b : X d} {j : Fin d}

structure Specs (d : ℕ) where
  q : X d
  b : X d
  j : Fin d
  factor : ℝ
  r : ℝ
  stepAx : q j = 1
  stepNorm : ‖q‖ ≤ 1
  barAx : b j = 1
  offsetPos : 0 < factor
  radiusPos : 0 < r
  radiusSmall : r ≤ 1 / 400000
  offsetSmall : ‖factor • (q-b)‖ ≤ 1 / 4000
  slopeSmall : 36 * r * ‖b-q‖ ≤ 1 / 8000
  offsetGap : ∀ i, (factor • (q-b)) i = 0 ∨ 4 * r ≤ |(factor • (q-b)) i|

theorem specs_exists (hq : q j = 1) (hq' : ‖q‖ ≤ 1) (hb : b j = 1) :
    ∃ P : Specs d, P.q = q ∧ P.b = b ∧ P.j = j := by
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖a • (q-b)‖ ≤ 1 / 4000 := by
    have ht : Tendsto (fun a : ℝ => ‖a • (q-b)‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ => ‖a • (q-b)‖) := by fun_prop
      simpa [ContinuousWithinAt] using (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    exact ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨a,ha,hsa⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and hsmall).exists
  have ha' : 0 < a := ha
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, 36 * r * ‖b-q‖ ≤ 1 / 8000 := by
    have hc : Continuous (fun r : ℝ => 36 * r * ‖b-q‖) := by fun_prop
    have ht : Tendsto (fun r : ℝ => 36 * r * ‖b-q‖) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    exact ht.eventually (ge_mem_nhds (by norm_num))
  have hg (i : Fin d) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (a • (q-b)) i = 0 ∨ 4 * r ≤ |(a • (q-b)) i| := by
    by_cases hi : (a • (q-b)) i = 0
    · exact Eventually.of_forall fun _ => Or.inl hi
    have ht : Tendsto (fun r : ℝ => 4*r) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using! (continuous_const.mul continuous_id :
        Continuous (fun r : ℝ => 4*r)).continuousWithinAt (x := 0) (s := Ioi 0)
    exact (ht.eventually (ge_mem_nhds (abs_pos.mpr hi))).mono fun _ h => Or.inr h
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 / 400000 ∧
      36*r*‖b-q‖ ≤ 1/8000 ∧ ∀ i, (a • (q-b)) i = 0 ∨ 4*r ≤ |(a • (q-b)) i| := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0:ℝ) < 1/400000 by norm_num)),hs,
      eventually_all.mpr hg] with r h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hr.exists
  exact ⟨⟨q,b,j,a,r,hq,hq',hb,ha',h₁,h₂,hsa,h₃,h₄⟩,rfl,rfl,rfl⟩

namespace Specs

variable (P : Specs d)

def eta : X d := P.factor • (P.q-P.b)
def Offset (ξ : X d) := ξ = 0 ∨ ξ = P.eta
def Beta (β : ℝ) := β = -16 ∨ β = 16

theorem eta_ax : P.eta P.j = 0 := by
  simp [eta,P.stepAx,P.barAx]

theorem offset_ax {ξ : X d} (h : P.Offset ξ) : ξ P.j = 0 := by
  rcases h with rfl | rfl
  · rfl
  · exact P.eta_ax

theorem offset_norm {ξ : X d} (h : P.Offset ξ) : ‖ξ‖ ≤ 1 / 4000 := by
  rcases h with rfl | rfl
  · norm_num
  · exact P.offsetSmall

theorem eta_gap (i : Fin d) : P.eta i / P.r = 0 ∨ 4 ≤ |P.eta i / P.r| := by
  rcases P.offsetGap i with h | h
  · exact Or.inl (div_eq_zero_iff.mpr (Or.inl h))
  · right
    rw [abs_div,abs_of_pos P.radiusPos,le_div_iff₀ P.radiusPos]
    exact h

def time (x : X d) : ℝ := (x P.j - 1/2) / P.r

def raw (x : X d) (i : Fin d) : ℝ :=
  (x i - P.q i / 2 - (x P.j - 1/2) * P.b i) / P.r

def side (ξ x : X d) (i : Fin d) : ℝ := P.raw x i - ξ i / P.r

def localPt (ξ : X d) (t : ℝ) (y : X d) : X d :=
  (1/2 : ℝ) • P.q + ξ + P.r • (t • P.b + y)

def center (ξ : X d) (β : ℝ) := P.localPt ξ β 0

def transverse (x : X d) : X d := x - (x P.j) • P.q

theorem raw_ax (x : X d) : P.raw x P.j = 0 := by
  rw [raw,P.stepAx,P.barAx,mul_one,sub_self,zero_div]

theorem side_ax {ξ : X d} (h : P.Offset ξ) (x : X d) :
    P.side ξ x P.j = 0 := by
  rw [side,P.raw_ax,P.offset_ax h,zero_div,sub_zero]

theorem localPt_ax {ξ y : X d} (h : P.Offset ξ) (t : ℝ) (hy : y P.j = 0) :
    P.localPt ξ t y P.j = 1/2 + P.r*t := by
  simp [localPt,P.stepAx,P.barAx,P.offset_ax h,hy]

theorem localPt_time {ξ y : X d} (h : P.Offset ξ) (t : ℝ) (hy : y P.j = 0) :
    P.time (P.localPt ξ t y) = t := by
  rw [time,P.localPt_ax h t hy,add_sub_cancel_left,mul_div_cancel_left₀ _ P.radiusPos.ne']

theorem localPt_side {ξ y : X d} (h : P.Offset ξ) (t : ℝ) (hy : y P.j = 0) (i : Fin d) :
    P.side ξ (P.localPt ξ t y) i = y i := by
  rw [side,raw,P.localPt_ax h t hy]
  simp only [localPt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [P.radiusPos.ne']
  ring

theorem time_ax (x : X d) : x P.j = 1/2 + P.r * P.time x := by
  rw [time,mul_div_cancel₀ _ P.radiusPos.ne',add_sub_cancel]

theorem reconstruct (ξ x : X d) : P.localPt ξ (P.time x) (P.side ξ x) = x := by
  ext i
  simp only [localPt,side,raw,time,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [P.radiusPos.ne']
  ring

theorem transverse_repr (ξ x : X d) :
    P.transverse x = ξ + (P.r * P.time x) • (P.b-P.q) + P.r • P.side ξ x := by
  unfold transverse
  conv_lhs => lhs; rw [← P.reconstruct ξ x]
  rw [P.time_ax x,localPt]
  module

end Specs

namespace Specs

variable (P : Specs d) {ξ x : X d} {β : ℝ}

theorem transverse_bound (hξ : P.Offset ξ) (ht : |P.time x| ≤ 36)
    (hy : ∀ i, |P.side ξ x i| ≤ 1) :
    ‖P.transverse x‖ < 1/1000 := by
  have hn : ‖P.side ξ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => (Real.norm_eq_abs _).le.trans (hy i)
  have h₁ : ‖(P.r * P.time x) • (P.b-P.q)‖ ≤ 1/8000 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,abs_of_pos P.radiusPos]
    apply le_trans _ P.slopeSmall
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ht P.radiusPos.le).trans_eq (mul_comm _ _)) (norm_nonneg _)
  have h₂ : ‖P.r • P.side ξ x‖ ≤ 1/400000 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos P.radiusPos]
    exact (mul_le_of_le_one_right P.radiusPos.le hn).trans P.radiusSmall
  rw [P.transverse_repr ξ x]
  refine (norm_add_le _ _).trans_lt ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (P.offset_norm hξ) h₁)) h₂).trans_lt ?_
  norm_num

theorem central_bound (ht : |P.time x| ≤ 36) :
    3/8 < x P.j ∧ x P.j < 5/8 := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hl' := mul_le_mul_of_nonneg_left hl P.radiusPos.le
  have hr' := mul_le_mul_of_nonneg_left hr P.radiusPos.le
  constructor <;> linarith only [P.time_ax x,P.radiusSmall,hl',hr']

theorem left_time (h : x P.j ≤ 1/2 - 24 * P.r) : P.time x ≤ -24 := by
  rw [time,div_le_iff₀ P.radiusPos]
  linarith

theorem right_time (h : 1/2 + 24 * P.r ≤ x P.j) : 24 ≤ P.time x := by
  rw [time,le_div_iff₀ P.radiusPos]
  linarith

theorem left_ball (h : ‖x‖ ≤ 1/4) : P.time x ≤ -24 := by
  have hx := (norm_le_pi_norm x P.j).trans h
  rw [Real.norm_eq_abs,abs_le] at hx
  exact P.left_time (by linarith [P.radiusSmall])

theorem right_ball (h : ‖x-P.q‖ ≤ 1/4) : 24 ≤ P.time x := by
  have hx := (norm_le_pi_norm (x-P.q) P.j).trans h
  rw [Real.norm_eq_abs,Pi.sub_apply,P.stepAx,abs_le] at hx
  exact P.right_time (by linarith [P.radiusSmall])

theorem strip_thin (hx : ‖P.transverse x‖ ≤ 1/1000)
    (hl : -1/1000 ≤ x P.j) (hr : x P.j ≤ 1+1/1000) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ‖x - a • P.q‖ ≤ 1/100 := by
  let a := min (max (x P.j) 0) 1
  have h : |x P.j-a| ≤ 1/1000 := by
    unfold a
    rw [abs_le]
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  refine ⟨a,le_min (le_max_right _ _) zero_le_one,min_le_right _ _,?_⟩
  have he : x - a • P.q = P.transverse x + (x P.j-a) • P.q := by
    rw [transverse,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h₁ := mul_le_of_le_one_right (abs_nonneg (x P.j-a)) P.stepNorm
  linarith

end Specs

end Milton.P8.Rigid
