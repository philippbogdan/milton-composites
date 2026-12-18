import Milton.Defs.Elastic
import Milton.Common.SmoothCutoff

/-!
Split a smooth balanced load over two intersecting open sets. After
an ordinary cutoff, transfer the force and first moment of the first
piece through the overlap. Both resulting loads are exactly balanced,
and their bounds are independent of the particular input function.
-/
noncomputable section
namespace Milton.Elastic.Chord.Join
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {U A B : Set (X d)} {f g : X d → X d} {b C : ℝ}

def Balanced (f : X d → X d) : Prop :=
  (∫ x, f x) = 0 ∧
    ∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)

structure Load (U : Set (X d)) (b : ℝ) (f : X d → X d) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ U
  bound : ∀ x, ‖f x‖ ≤ b
  balanced : Balanced f

def Transfer (W K : Set (X d)) (C : ℝ) : Prop :=
  ∀ (b : ℝ), 0 ≤ b → ∀ f : X d → X d, ContDiff ℝ ∞ f →
    tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ b) →
    ∃ g : X d → X d, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      (∫ x, g x) = (∫ x, f x) ∧
      (∀ i j, (∫ x, x i * g x j) = (∫ x, x i * f x j)) ∧
      ∀ x, ‖g x‖ ≤ C*b

private theorem compact_load (hu : Bornology.IsBounded U)
    (hf : tsupport f ⊆ U) : HasCompactSupport f :=
  hu.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hf.trans subset_closure)

private theorem moment_integrable (hf : Continuous f) (hc : HasCompactSupport f)
    (i j : Fin d) : Integrable (fun x => x i * f x j) := by
  apply ((continuous_apply i).mul ((continuous_apply j).comp hf)).integrable_of_hasCompactSupport
  apply hc.mono
  intro x hx h
  exact hx (by simp [h])

private theorem moment_sub (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hk : HasCompactSupport g) (i j : Fin d) :
    (∫ x, x i * (f-g) x j) = (∫ x, x i * f x j) - (∫ x, x i * g x j) := by
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (moment_integrable hf hc i j) (moment_integrable hg hk i j)

private theorem balance_of_match (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hk : HasCompactSupport g)
    (h₀ : (∫ x, g x) = (∫ x, f x))
    (h₁ : ∀ i j, (∫ x, x i * g x j) = (∫ x, x i * f x j)) :
    Balanced (f-g) := by
  constructor
  · simp only [Pi.sub_apply]
    rw [integral_sub (hf.integrable_of_hasCompactSupport hc)
      (hg.integrable_of_hasCompactSupport hk),h₀,sub_self]
  · intro i j
    rw [moment_sub hf hc hg hk,moment_sub hf hc hg hk,h₁,h₁,sub_self,sub_self]

private theorem balance_sub (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hk : HasCompactSupport g) (h : Balanced f)
    (h' : Balanced g) : Balanced (f-g) := by
  constructor
  · simp only [Pi.sub_apply]
    rw [integral_sub (hf.integrable_of_hasCompactSupport hc)
      (hg.integrable_of_hasCompactSupport hk),h.1,h'.1,sub_zero]
  · intro i j
    rw [moment_sub hf hc hg hk,moment_sub hf hc hg hk,h.2 i j,h'.2 i j]

theorem split_load (ho : IsOpen A) (ho' : IsOpen B)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (htr : Transfer (A ∩ B) (closure A) C) (hb : 0 ≤ b) (hf : Load (A ∪ B) b f) :
    ∃ p q, p + q = f ∧ Load A ((2+C)*b) p ∧ Load B ((2+C)*b) q := by
  have hfc := compact_load (hA.union hB) hf.support
  have hd : tsupport f \ B ⊆ A := fun x hx => (hf.support hx.1).resolve_right hx.2
  have hK : IsCompact (tsupport f \ B) :=
    (show IsCompact (tsupport f) from hfc).inter_right ho'.isClosed_compl
  obtain ⟨ζ,hζ,_,hs,hbζ,hnear⟩ := Milton.smooth_cutoff hK ho hd
  let u := ζ • f
  have hu : ContDiff ℝ ∞ u := hζ.smul hf.smooth
  have hus : tsupport u ⊆ A := (tsupport_smul_subset_left ζ f).trans hs
  have huc := compact_load hA hus
  have hub (x) : ‖u x‖ ≤ b := by
    change ‖ζ x • f x‖ ≤ b
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hbζ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbζ x).2).trans (hf.bound x)
  have hrest : tsupport (f-u) ⊆ B := by
    intro x hx
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    by_cases ht : x ∈ tsupport f
    · filter_upwards [hnear x ⟨ht,hn⟩] with y hy
      simp [u,hy]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
      simp [u,hy]
  obtain ⟨g,hg,hgc,hgs,h₀,h₁,hgb⟩ := htr b hb u hu (hus.trans subset_closure) hub
  let p := u-g
  have hp : ContDiff ℝ ∞ p := hu.sub hg
  have hps : tsupport p ⊆ A :=
    (tsupport_sub u g).trans (union_subset hus (hgs.trans inter_subset_left))
  have hpc := compact_load hA hps
  have hbal : Balanced p := balance_of_match hu.continuous huc hg.continuous hgc h₀ h₁
  have hpb (x) : ‖p x‖ ≤ b+C*b := (norm_sub_le _ _).trans (add_le_add (hub x) (hgb x))
  refine ⟨p,f-p,add_sub_cancel _ _,⟨hp,hps,?_,hbal⟩,
    ⟨hf.smooth.sub hp,?_,?_,balance_sub hf.smooth.continuous hfc hp.continuous hpc
      hf.balanced hbal⟩⟩
  · intro x
    linarith only [hpb x,hb]
  · rw [show f-p = f-u+g by unfold p; abel]
    exact (tsupport_add _ _).trans (union_subset hrest (hgs.trans inter_subset_right))
  · intro x
    exact (norm_sub_le (f x) (p x)).trans
      ((add_le_add (hf.bound x) (hpb x)).trans (by right; ring))

end Milton.Elastic.Chord.Join
