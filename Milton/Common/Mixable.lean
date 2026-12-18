import Milton.Defs.Bounds

/-!
The simultaneous energy inequalities for a two-child layer. Each sign
allows its own pair of means. The same pair of effective tensors must
satisfy every inequality.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Set
variable {d : ℕ}

/-- Both signed upper trials at a single interface. -/
def layerOK (A B R : Pair d) (k : Frequency d) (t : ℝ) : Prop :=
  ∀ (σ : Sign) (F G : V d),
    symbol σ (frequency (cube d) k) (F - G) →
    quad (pick R σ) (t • F + (1-t) • G) ≤
      t * quad (pick A σ) F + (1-t) * quad (pick B σ) G

/-- A fixed-fraction closure is stable under the two-child construction. -/
def mixable (S : Set (Pair d)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ k : Frequency d, k ≠ 0 →
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ R ∈ S, layerOK A B R k t

theorem layerOK.mean {A B R : Pair d} {k : Frequency d} {t : ℝ}
    (h : layerOK A B R k t) (σ : Sign) (F : V d) :
    quad (pick R σ) F ≤ t * quad (pick A σ) F + (1-t) * quad (pick B σ) F := by
  have hj : symbol σ (frequency (cube d) k) (F - F) := by
    rw [sub_self]
    cases σ with
    | plus => exact ⟨0, by intro i j; simp⟩
    | minus => intro i; simp
  simpa [← add_smul] using h σ F F hj

end Milton.Bounds
