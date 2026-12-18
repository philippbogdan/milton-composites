import Milton.P5.TreeMoments

/-! Extract the coefficients from simultaneous real-power measurements.
No continuity in the specimen, or in the rank of an approximating
laminate, enters this extraction. -/
noncomputable section
namespace Milton.P5
open Set

private theorem at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, 0 < x → x < 1/8 → |f x| ≤ x*g x) : f 0 = 0 := by
  have hc : closure (Ioo (0:ℝ) (1/8)) ⊆ {x | |f x| ≤ x*g x} :=
    closure_minimal (fun x hx => h x hx.1 hx.2) (isClosed_le hf.abs (continuous_id.mul hg))
  rw [closure_Ioo (by norm_num)] at hc
  have he : |f 0| ≤ 0*g 0 := hc ⟨le_rfl, by norm_num⟩
  apply abs_eq_zero.mp
  exact le_antisymm (by simpa using he) (abs_nonneg _)

private theorem coefficients (a b c : ℝ)
    (h : ∀ t, 0 < t → t < 1/8 → |t*a+t^2*b+t^3*c| ≤ 256*t^4) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ : ∀ t, 0 < t → t < 1/8 → |a+t*b+t^2*c| ≤ t*(256*t^2) := by
    intro t ht ht'
    have hh := abs_le.mp (h t ht ht')
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith only [hh.1,hh.2]
  have ha := at_zero (f := fun t => a+t*b+t^2*c) (g := fun t => 256*t^2)
    (by fun_prop) (by fun_prop) h₁
  norm_num at ha
  subst a
  have h₂ : ∀ t, 0 < t → t < 1/8 → |b+t*c| ≤ t*(256*t) := by
    intro t ht ht'
    have hh := abs_le.mp (h₁ t ht ht')
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith only [hh.1,hh.2]
  have hb := at_zero (f := fun t => b+t*c) (g := fun t => 256*t)
    (by fun_prop) (by fun_prop) h₂
  norm_num at hb
  subst b
  refine ⟨rfl,rfl,?_⟩
  apply at_zero (f := fun _ => c) (g := fun _ => 256) continuous_const continuous_const
  intro t ht ht'
  have hh := abs_le.mp (h₂ t ht ht')
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith only [hh.1,hh.2]

theorem Fits.identify {D E : Moments} {L : Law} (hd : Fits D L) (he : Fits E L)
    {v e : V} (hv : v 0^2 + v 1^2 ≤ 2) (he' : v 0*e 0 + v 1*e 1 = 1)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) :
    frac D = frac E ∧ μ D (signal s v) = μ E (signal s v) ∧
      K D (signal s v) (signal s v) = K E (signal s v) (signal s v) := by
  let p := signal s v
  have eq := coefficients (frac D - frac E) (μ E p - μ D p) (K D p p - K E p p) (by
    intro t ht ht'
    have h₁ := abs_le.mp (hd hs hs' ht ht' hv he')
    have h₂ := abs_le.mp (he hs hs' ht ht' hv he')
    unfold p
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])
  exact ⟨sub_eq_zero.mp eq.1,(sub_eq_zero.mp eq.2.1).symm,sub_eq_zero.mp eq.2.2⟩

end Milton.P5
