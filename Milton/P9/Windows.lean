import Milton.P9.SweepCuts
import Milton.P9.SweepBalance

/-!
# Local geometry used by both kinds of sweep

Each window contains two bars. At its two ends and in the middle,
closed pieces carry rigid translations. A stress can be nonzero only on
these pieces or on the bars. The bound covers the full stress and both
axial coefficients, so that scaling a local solution changes one number.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Set
open scoped ContDiff
variable {d : ℕ}

structure Window (d : ℕ) where
  i : Fin d
  o : X d
  w : ℝ
  r : ℝ
  hr : 0 < r
  m : X d
  l : X d
  hm : m i = 1
  hl : l i = 1

namespace Window
variable (g : Window d)

def left : Bar d := lowerBar g.i g.o g.m g.hm g.w g.r g.hr
def right : Bar d := upperBar g.i g.o g.l g.hl g.w g.r g.hr

def bar (s : Bool) : Bar d := if s then g.right else g.left

def zone (B : ℝ) : Set (X d) := shell g.i g.o g.w B

def solid (B : ℝ) : Set (X d) :=
  foot g.i g.o g.w B g.r ∪ waist g.i g.o g.w B g.r ∪ head g.i g.o g.w B g.r

structure Fits (B : ℝ) : Prop where
  width : 0 < g.w
  radius : g.r ≤ g.w/16
  bound : 1 ≤ B
  low : ‖g.m‖ ≤ B
  high : ‖g.l‖ ≤ B

structure Carries (B : ℝ) (p : ℝ → ℝ) (C : ℝ) (y : Field d) : Prop where
  smooth : ContDiff ℝ ∞ y
  inside : tsupport y ⊆ g.zone B
  bound : ∀ x, ‖y x‖ ≤ C
  onSolid : ∀ x, y x ≠ 0 → x ∈ g.solid B ∨ ∃ s, x ∈ (g.bar s).region
  axial : ∀ s, ∃ t : ℝ, |t| ≤ C ∧ ∀ z ∈ barBox d,
    y ((g.bar s).point z) = t • (g.bar s).profile p z

variable {g} {B C D : ℝ} {p : ℝ → ℝ} {y : Field d}

theorem Fits.cuts (h : g.Fits B) : Cuts g.i g.o g.w B g.r g.left g.right :=
  Milton.P9.cuts h.width h.bound h.radius h.low h.high

theorem Fits.compact (h : g.Fits B) : IsCompact (g.solid B) :=
  (h.cuts.foot_compact.union h.cuts.waist_compact).union h.cuts.head_compact

theorem Fits.slopes (h : g.Fits B) (s : Bool) : ‖(g.bar s).b‖ ≤ B := by
  cases s
  · exact h.low
  · exact h.high

theorem Fits.cleared (h : g.Fits B) (s : Bool) {x : X d} (hx : x ∈ (g.bar s).region) :
    x ∈ g.zone B ∧ g.w/4 < |x g.i - g.o g.i| ∧ |x g.i - g.o g.i| < (3/4)*g.w := by
  cases s
  · obtain ⟨hx,h₁,h₂⟩ := h.cuts.low x hx
    exact ⟨hx,lt_abs.mpr (Or.inr (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨hx,h₁,h₂⟩ := h.cuts.high x hx
    exact ⟨hx,lt_abs.mpr (Or.inl (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem Fits.bar_inside (h : g.Fits B) (s : Bool) : (g.bar s).region ⊆ g.zone B :=
  fun _ hx => (h.cleared s hx).1

theorem Fits.bar_disjoint (h : g.Fits B) {s t : Bool} (hst : s ≠ t) :
    Disjoint (g.bar s).region (g.bar t).region := by
  cases s <;> cases t
  · exact (hst rfl).elim
  · exact h.cuts.apart
  · exact h.cuts.apart.symm
  · exact (hst rfl).elim

theorem Carries.mono (h : g.Carries B p C y) (he : C ≤ D) : g.Carries B p D y := by
  refine ⟨h.smooth,h.inside,fun x => (h.bound x).trans he,h.onSolid,fun s => ?_⟩
  obtain ⟨t,ht,hp⟩ := h.axial s
  exact ⟨t,ht.trans he,hp⟩

theorem Carries.scale (h : g.Carries B p C y) (a : ℝ) :
    g.Carries B p (|a| * C) (fun x => a • y x) := by
  refine ⟨h.smooth.const_smul _,?_,?_,?_,?_⟩
  · apply Subset.trans _ h.inside
    apply closure_mono
    intro x hx he
    exact hx (by simp [he])
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · exact fun x hx => h.onSolid x (fun he => hx (by rw [he,smul_zero]))
  · intro s
    obtain ⟨t,ht,hp⟩ := h.axial s
    refine ⟨a*t,?_,fun z hz => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    · rw [hp z hz,smul_smul]

theorem carries {i : Fin d} {o m l : X d} {hm : m i = 1} {hl : l i = 1}
    {w r : ℝ} {hr : 0 < r} {a b ε : ℝ} {P Q : X d → ℝ} {f : X d → X d}
    (h : Sweep i p w r hr B C ε o m l hm hl a b y P Q f)
    (hw : 0 < w) (hr' : r ≤ w/16) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (Window.mk i o w r hr m l hm hl).Carries B p (max C (B/r^(d-1))) y := by
  refine ⟨h.stress,h.stress_support,fun x => (h.stress_bound x).trans (le_max_left _ _),
    fun x hx => ?_,?_⟩
  · rcases h.cutSupport hw hr' x hx with h|h|h|h|h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨false,h⟩
    · exact Or.inr ⟨true,h⟩
  · have he (t : ℝ) (ht : |t| ≤ B) : |t/r^(d-1)| ≤ max C (B/r^(d-1)) := by
      rw [abs_div,abs_of_pos (pow_pos hr _)]
      exact (div_le_div_of_nonneg_right ht (by positivity)).trans (le_max_right _ _)
    rintro (_|_)
    · exact ⟨_,he a ha,h.lower_axial⟩
    · exact ⟨_,he b hb,h.upper_axial⟩

end Window
end Milton.P9
