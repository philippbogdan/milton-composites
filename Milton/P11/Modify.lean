import Milton.P11.Curvature
import Milton.P11.Primitive

/-! Turning a uniformly small loss of mass into a uniformly small
change in the potential and its slope, without changing either affine
tail. The same mask can be used for any input potential. -/
noncomputable section
namespace Milton.P11.Profile

open MeasureTheory Filter
open scoped ContDiff

variable {a b ε δ : ℝ} {p f : ℝ → ℝ}

theorem modify (h : a < b) (hl : b-a ≤ 4) (hδ : 0 < δ)
    (hsmall : δ ≤ (b-a)/1000) (he : δ ≤ ε/1000)
    (hp : ContDiff ℝ ∞ p) (hpr : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hpo : ∀ t, t ∉ Set.Ioo a b → p t = 0)
    (hm : (∫ t in a..b, 1 - p t) ≤ δ)
    (hf : ContDiff ℝ ∞ f) (hfo : ∀ t, t ∉ Set.Ioo a b → deriv (deriv f) t = 0)
    (hfr : ∀ t, |deriv (deriv f) t| ≤ 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, t ∉ Set.Ioo a b → g t = f t) ∧
      (∀ t, |g t - f t| ≤ ε) ∧ (∀ t, |deriv g t - deriv f t| ≤ ε) ∧
      (∀ t, |deriv (deriv g) t| ≤ 2) ∧
      (∀ t, p t = 0 → deriv (deriv g) t = 0) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  obtain ⟨D,hd,hdo,hdb,hdz,hi,hi',hc⟩ :=
    restore h hδ hsmall hp hpr hpo hm hf'' hfo hfr
  let g := f + twice a D
  have derivAdd {r s : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) :
      deriv (r + s) = deriv r + deriv s := by
    funext t
    exact (((contDiff_infty_iff_deriv.mp hr).1 t).hasDerivAt.add
      ((contDiff_infty_iff_deriv.mp hs).1 t).hasDerivAt).deriv
  have hg₁ : deriv g = deriv f + prim a D := by
    rw [show g = f + twice a D from rfl, derivAdd hf (smooth_twice a hd),
      deriv_twice a hd.continuous]
  have hg₂ : deriv (deriv g) = deriv (deriv f) + D := by
    rw [hg₁, derivAdd hf' (smooth_prim a hd), deriv_prim a hd.continuous]
  refine ⟨g,hf.add (smooth_twice a hd),?_,?_,?_,?_,?_⟩
  · intro t ht
    simp only [g, Pi.add_apply, twice_zero hd.continuous hdo hi hi' t ht, add_zero]
  · intro t
    simp only [g, Pi.add_apply, add_sub_cancel_left]
    exact (twice_bound hl hd hdo hi hi' hδ hc t).trans (by linarith)
  · intro t
    rw [hg₁, Pi.add_apply, add_sub_cancel_left]
    exact (prim_bound hd.continuous hdo hi hδ hc t).trans (by linarith)
  · rw [hg₂]
    exact hdb
  · rw [hg₂]
    exact hdz

theorem for_masks (h : a < b) (hl : b-a ≤ 4) (hδ : 0 < δ)
    (hsmall : δ ≤ (b-a)/1000) (he : δ ≤ ε/1000)
    {p : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpr : ∀ j t, p j t ∈ Set.Icc (0 : ℝ) 1)
    (hpo : ∀ j t, t ∉ Set.Ioo a b → p j t = 0)
    (hm : ∀ j, (∫ t in a..b, 1 - p j t) ≤ δ)
    (hz : ∀ t, t ∉ S → ∀ᶠ j in atTop, p j t = 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfo : ∀ t, t ∉ Set.Ioo a b → deriv (deriv f) t = 0)
    (hfr : ∀ t, |deriv (deriv f) t| ≤ 1) :
    ∃ g : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j t, t ∉ Set.Ioo a b → g j t = f t) ∧
      (∀ j t, |g j t - f t| ≤ ε) ∧ (∀ j t, |deriv (g j) t - deriv f t| ≤ ε) ∧
      (∀ j t, |deriv (deriv (g j)) t| ≤ 2) ∧
      (∀ t, t ∉ S → ∀ᶠ j in atTop, deriv (deriv (g j)) t = 0) := by
  choose g hg using fun j => modify h hl hδ hsmall he (hp j) (hpr j) (hpo j)
    (hm j) hf hfo hfr
  refine ⟨g,fun j => (hg j).1,fun j => (hg j).2.1,fun j => (hg j).2.2.1,
    fun j => (hg j).2.2.2.1,fun j => (hg j).2.2.2.2.1,?_⟩
  intro t ht
  filter_upwards [hz t ht] with j hj
  exact (hg j).2.2.2.2.2 t hj

end Milton.P11.Profile
