import Milton.P8.RigidGrid
import Mathlib.Tactic.Linarith

/-!
Integer vertices are separated in the maximum norm. A point observed
in two step tubes is either in the common end neighborhood or is near
the interior of the very same directed step.
-/
noncomputable section
namespace Milton.P8.Rigid.Grid
open Milton.Elastic

variable {d k : ℕ} {a b p x y : X d} {i i' : Dir d} {s t : ℝ}

def Point (a : X d) : Prop := ∀ l, ∃ n : ℤ, a l = (n : ℝ)

theorem binary (i : Dir d) (l : Fin d) : step i l = 0 ∨ step i l = 1 := by
  cases i with
  | none => exact Or.inr rfl
  | some j =>
    by_cases h : l = j
    · subst l; exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne h _)

theorem step_injective (hd : dimOK d) : Function.Injective (step (d := d)) := by
  have hd' : 2 ≤ d := by unfold dimOK at hd; omega
  have hn (j : Fin d) : step (some j) ≠ step none := by
    have hn : ∃ l : Fin d, l ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1,by omega⟩, by intro he; have hh := congrArg Fin.val he; simp [hj] at hh⟩
      · exact ⟨⟨0,by omega⟩, by intro he; exact hj (congrArg Fin.val he.symm)⟩
    obtain ⟨l,h⟩ := hn
    intro he
    have h' := congrFun he l
    simp [step,h] at h'
  rintro (_|j) (_|l) he
  · rfl
  · exact False.elim (hn l he.symm)
  · exact False.elim (hn j he)
  · by_contra h
    have h' : j ≠ l := fun e => h (congrArg some e)
    have h₁ := congrFun he j
    simp [step,h'] at h₁

theorem step_bound (i : Dir d) : ‖step i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro l
  rcases binary i l with h | h <;> simp [h]

theorem Point.next (ha : Point a) (i : Dir d) : Point (a + step i) := by
  intro l
  obtain ⟨n,hn⟩ := ha l
  rcases binary i l with h | h
  · exact ⟨n,by rw [Pi.add_apply,hn,h,add_zero]⟩
  · exact ⟨n+1,by rw [Pi.add_apply,hn,h]; push_cast; rfl⟩

theorem Point.start (N : ℕ) (h : Fin k) (i : Dir d) (j : ℕ) (z : Fin d → ℤ) :
    Point (Rigid.start N h i j z) := by
  intro l
  rcases binary i l with hs | hs
  · refine ⟨(h.val : ℤ)*2^l.val + N*z l, ?_⟩
    simp [Rigid.start,hub,periodVec,hs]
  · refine ⟨(h.val : ℤ)*2^l.val + j + N*z l, ?_⟩
    simp [Rigid.start,hub,periodVec,hs]

theorem Point.eq (ha : Point a) (hb : Point b) (h : ‖a-b‖ < 1) : a = b := by
  ext l
  have hl := (norm_le_pi_norm (a-b) l).trans_lt h
  obtain ⟨m,hm⟩ := ha l
  obtain ⟨n,hn⟩ := hb l
  rw [Pi.sub_apply, hm, hn, Real.norm_eq_abs, ← Int.cast_sub] at hl
  have hs : |m-n| < 1 := by exact_mod_cast hl
  rw [hm,hn,sub_eq_zero.mp (Int.abs_lt_one_iff.mp hs)]

theorem triangle (x y z : X d) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem near_left (ht : 0 ≤ t) (hx : ‖(x-a) - t • step i‖ ≤ 1/100) :
    ‖x-a‖ ≤ 1/100 + t := by
  have h : ‖t • step i‖ ≤ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (step_bound i)
  exact (show ‖x-a‖ ≤ ‖(x-a)-t • step i‖ + ‖t • step i‖ by
    simpa only [sub_zero] using triangle (x-a) (t • step i) 0).trans (add_le_add hx h)

theorem near_right (ht : t ≤ 1) (hx : ‖(x-a) - t • step i‖ ≤ 1/100) :
    ‖x-(a+step i)‖ ≤ 1/100 + (1-t) := by
  rw [show x-(a+step i) = ((x-a)-t • step i) - (1-t) • step i by
    rw [sub_smul,one_smul]; abel]
  refine (norm_sub_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr ht) (step_bound i)

theorem point_end (hb : Point b) (hp : Point p) (hy : Along b (step i) y)
    (hpy : ‖y-p‖ ≤ 1/4) : EndsAt b (step i) p := by
  obtain ⟨s,hs,hs',hy⟩ := hy
  have h : ‖p-y‖ ≤ 1/4 := by rwa [norm_sub_rev]
  rcases le_total s (1/2) with h₀ | h₁
  · have hu := (near_left hs hy).trans (add_le_add le_rfl h₀)
    exact Or.inl (hp.eq hb ((triangle p y b).trans_lt
      ((add_le_add h hu).trans_lt (by norm_num))))
  · have h₀ : 1-s ≤ 1/2 := by linarith only [h₁]
    have hu := (near_right hs' hy).trans (add_le_add le_rfl h₀)
    exact Or.inr (hp.eq (hb.next i) ((triangle p y (b+step i)).trans_lt
      ((add_le_add h hu).trans_lt (by norm_num))))

theorem step_difference_le (i i' : Dir d) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖t • step i - s • step i'‖ ≤ max t s := by
  apply (pi_norm_le_iff_of_nonneg (ht.trans (le_max_left _ _))).mpr
  intro l
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs]
  have ht' := le_max_left t s
  have hs' := le_max_right t s
  rcases binary i l with h | h <;> rcases binary i' l with h' | h' <;>
    rw [h,h'] <;> apply abs_le.mpr <;> constructor <;> linarith

theorem step_difference_small (hd : dimOK d)
    (ht : 1/10 ≤ t) (hs : 1/10 ≤ s)
    (h : ‖t • step i - s • step i'‖ ≤ 3/100) : i = i' := by
  apply step_injective hd
  ext l
  have hl := (norm_le_pi_norm _ l).trans h
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs] at hl
  rcases abs_le.mp hl with ⟨h₁,h₂⟩
  rcases binary i l with u | u <;> rcases binary i' l with v | v <;>
    rw [u,v] at h₁ h₂ ⊢ <;> linarith

end Milton.P8.Rigid.Grid
