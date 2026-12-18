import Milton.P9.Bars

/-!
# Paired axial stresses

A compact piece centered at o crosses a gap of order w. At the two
ends it has exact normalized pressure loads, at the center a small
discrepancy. Both straight portions have prescribed shear, pressure
and location. We keep the pressure fixed during this construction,
before the replacement of the straight portions by joints.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

def slab (i : Fin d) (o : X d) (w B s t : ℝ) : Set (X d) :=
  {x | x i - o i ∈ Icc (s*w) (t*w) ∧
    ∀ j ≠ i, |x j - o j| ≤ (6*B+1)*w}

def lowerBar (i : Fin d) (o m : X d) (h : m i = 1) (w r : ℝ) (hr : 0 < r) : Bar d :=
  ⟨i,o - (w/2) • m,m,h,r,hr⟩

def upperBar (i : Fin d) (o l : X d) (h : l i = 1) (w r : ℝ) (hr : 0 < r) : Bar d :=
  ⟨i,o + (w/2) • l,l,h,r,hr⟩

structure Sweep (i : Fin d) (p : ℝ → ℝ) (w r : ℝ) (hr : 0 < r) (B C ε : ℝ)
    (o m l : X d) (hm : m i = 1) (hl : l i = 1) (a b : ℝ)
    (σ : Field d) (P Q : X d → ℝ) (g : X d → X d) : Prop where
  stress : ContDiff ℝ ∞ σ
  lower : ContDiff ℝ ∞ P
  upper : ContDiff ℝ ∞ Q
  collar : ContDiff ℝ ∞ g
  stress_support : tsupport σ ⊆ slab i o w B (-6) 6
  lower_support : tsupport P ⊆ slab i o w B (-6) (-3)
  upper_support : tsupport Q ⊆ slab i o w B 3 6
  collar_support : tsupport g ⊆ slab i o w B (-1/8) (1/8)
  lower_mass : (∫ x, P x) = 1
  upper_mass : (∫ x, Q x) = 1
  lower_moment : ∀ j, (∫ x, x j * P x) = o j
  upper_moment : ∀ j, (∫ x, x j * Q x) = o j
  div : ∀ x, divStress σ x = P x • (a • m) - Q x • (b • l) + g x
  stress_bound : ∀ x, ‖σ x‖ ≤ C
  lower_bound : ∀ x, |P x| ≤ C
  upper_bound : ∀ x, |Q x| ≤ C
  collar_bound : ∀ x, ‖g x‖ ≤ ε
  straight : m = l → a = b → ∀ x, g x = 0
  lower_axial : ∀ z ∈ barBox d, σ ((lowerBar i o m hm w r hr).point z) =
    (a / r^(d-1)) • (lowerBar i o m hm w r hr).profile p z
  upper_axial : ∀ z ∈ barBox d, σ ((upperBar i o l hl w r hr).point z) =
    (b / r^(d-1)) • (upperBar i o l hl w r hr).profile p z
  lower_strip : ∀ x, |x i - o i + w/2| < r → σ x ≠ 0 →
    x ∈ interior (lowerBar i o m hm w r hr).region
  upper_strip : ∀ x, |x i - o i - w/2| < r → σ x ≠ 0 →
    x ∈ interior (upperBar i o l hl w r hr).region

end Milton.P9
