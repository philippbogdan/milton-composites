import Milton.P9.PairedLoad
import Milton.P9.CollarTotal

/-!
Assemble the individual end loads and collar of one pair. The two
members are split equally in force and have opposite geometric offsets.
-/
noncomputable section
namespace Milton.P9.Pair
open Milton.Elastic MeasureTheory Set

variable {d M : ℕ} {i : Fin d} {k : FaceTile M i}
variable {p : ℝ → ℝ} {w r B C ε : ℝ} {hr : 0 < r}
variable {m l : X d} {hm : m i = 1} {hl : l i = 1} {a b : ℝ}
variable {σ : Field d} {P Q : X d → ℝ} {g : X d → X d}
variable {o x : X d} {K : Set (X d)}

theorem lower_density (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g) :
    Density o C P := ⟨h.lower,h.lower_compact,h.lower_bound,h.lower_mass,h.lower_moment⟩

theorem upper_density (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g) :
    Density o C Q := ⟨h.upper,h.upper_compact,h.upper_bound,h.upper_mass,h.upper_moment⟩

theorem collar (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g)
    (hk : slab i o w B (-1/8) (1/8) ⊆ K) :
    Packet K ε o (b • l-a • m) g :=
  ⟨h.collar,h.collar_compact,h.collar_support.trans hk,
    h.collar_bound,h.balance.1,h.balance.2⟩

@[simp] theorem step_i (M : ℕ) (i : Fin d) : step M i i = M := by simp [step]

theorem step_ne (M : ℕ) {i j : Fin d} (h : j ≠ i) : step M i j = 0 := by
  simp [step,h]

theorem lower_inside (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g)
    (hw : 0 < w) (ho : o i = M)
    (hfit : ∀ y ∈ slab i o w B (-6) 6, ∀ j ≠ i, |y j - tileCenter i k 0 j| ≤ 1/4)
    (hx : x ∈ tsupport P) : x ∈ tileSlot i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) := by
  obtain ⟨⟨h₁,h₂⟩,ht⟩ := h.lower_support hx
  exact ⟨⟨by linarith,by linarith⟩,hfit x ⟨⟨h₁,by linarith⟩,ht⟩⟩

theorem upper_inside (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g)
    (hw : 0 < w) (ho : o i = M)
    (hfit : ∀ y ∈ slab i o w B (-6) 6, ∀ j ≠ i, |y j - tileCenter i k 0 j| ≤ 1/4)
    (hx : x + step M i ∈ tsupport Q) : x ∈ tileSlot i k (3*w) (6*w) := by
  obtain ⟨⟨h₁,h₂⟩,ht⟩ := h.upper_support hx
  have ha := hfit (x+step M i) ⟨⟨by linarith,h₂⟩,ht⟩
  simp only [Pi.add_apply,ho,step_i,add_sub_cancel_right] at h₁ h₂
  refine ⟨⟨h₁,h₂⟩,?_⟩
  intro j hj
  simpa only [Pi.add_apply,step_ne M hj,add_zero] using ha j hj

theorem shifted_center (i : Fin d) (k : FaceTile M i) (j : Fin d) :
    tileCenter i k M j - step M i j = tileCenter i k 0 j := by
  by_cases hj : j = i
  · subst j; simp [tileCenter]
  · simp [tileCenter,hj,step_ne M hj]

theorem pair_center {o o' z : X d} (h : o + o' = (2:ℝ) • z) (j : Fin d) :
    (o j + o' j)/2 = z j := by
  have hh : o j + o' j = 2*z j := congrFun h j
  linarith

theorem pair_force {v u : X d} (hv : (2*a) • m = v) (hu : (2*b) • l = u) :
    (2:ℝ) • (b • l - a • m) = u-v := by
  rw [smul_sub,smul_smul,smul_smul,hv,hu]

theorem bool_sum {E : Type} [AddCommMonoid E] (f : Bool → E) :
    (∑ s, f s) = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp

theorem half_sum (x y a : ℝ) (m : X d) :
    ((x+y)/2) • ((2*a) • m) = x • (a • m) + y • (a • m) := by
  rw [← add_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem pair_div {o : Bool → X d} {σ : Bool → Field d} {P Q : Bool → X d → ℝ}
    {g : Bool → X d → X d}
    (h : ∀ s, Sweep i p w r hr B C ε (o s) m l hm hl a b (σ s) (P s) (Q s) (g s))
    {v u : X d} (hv : (2*a) • m = v) (hu : (2*b) • l = u) (x : X d) :
    (∑ s, divStress (σ s) x) =
      average (P false) (P true) x • v - average (Q false) (Q true) x • u +
        (g false + g true) x := by
  rw [bool_sum,(h false).div,(h true).div,Pi.add_apply,← hv,← hu,
    average,average,half_sum,half_sum]
  abel

end Milton.P9.Pair
