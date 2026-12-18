import Milton.P11.Masks
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
A small smooth function can have derivative one on a fixed compact
set disjoint from the rationals. Rational mesh endpoints all miss the
set. Use a smooth cutoff on each occupied mesh interval. Only finitely
many intervals are needed, and their supports are disjoint.
-/
noncomputable section
namespace Milton.P11

open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem small_sawtooth {S : Set ℝ} (hS : IsCompact S) (hQ : ∀ q : ℚ, (q:ℝ) ∉ S)
    (j : ℕ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, |h x| ≤ 1 / ((j:ℝ)+1)) ∧
      ∀ x ∈ S, deriv h x = 1 := by
  let d := (j:ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  let L (k : ℤ) := (k:ℝ)/d
  have hL (k : ℤ) : L k ∉ S := by
    simpa [L,d] using hQ ((k:ℚ)/((j:ℚ)+1))
  have hmono : Monotone L := by
    intro k l hkl
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hkl) hd.le
  let I (k : ℤ) := Ioo (L k) (L (k+1))
  have hcov : S ⊆ ⋃ k, I k := by
    intro x hx
    let k := ⌊x*d⌋
    have hl : L k ≤ x := (div_le_iff₀ hd).mpr (Int.floor_le _)
    have hr : x < L (k+1) := (lt_div_iff₀ hd).mpr (by
      rw [Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one _)
    exact mem_iUnion.mpr ⟨k,hl.lt_of_ne (fun he => hL _ (he.symm ▸ hx)),hr⟩
  have huniq {x : ℝ} {k l : ℤ} (hk : x ∈ I k) (hl : x ∈ I l) : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · exact (not_lt_of_ge (hmono (Int.add_one_le_of_lt h)) (hl.1.trans hk.2)).elim
    · exact h
    · exact (not_lt_of_ge (hmono (Int.add_one_le_of_lt h)) (hk.1.trans hl.2)).elim
  let C (k : ℤ) := S ∩ Icc (L k) (L (k+1))
  have hC (k : ℤ) : IsCompact (C k) := hS.inter_right isClosed_Icc
  have hCI (k : ℤ) : C k ⊆ I k := by
    rintro x ⟨hx,hl,hr⟩
    exact ⟨hl.lt_of_ne (fun he => hL _ (he.symm ▸ hx)), hr.lt_of_ne (fun he => hL _ (he ▸ hx))⟩
  choose ζ hζ _ hs hb he using fun k => smooth_cutoff (hC k) isOpen_Ioo (hCI k)
  let v (k : ℤ) (x : ℝ) := ζ k x * (x - L k)
  have hv (k : ℤ) (x : ℝ) (hx : x ∉ I k) : v k x = 0 := by
    have hz := Function.support_subset_iff'.mp ((subset_tsupport _).trans (hs k)) x hx
    simp [v,hz]
  obtain ⟨J,hJ⟩ := hS.elim_finite_subcover I (fun _ => isOpen_Ioo) hcov
  let g := fun x => ∑ k ∈ J, v k x
  have hg {k : ℤ} (hk : k ∈ J) {x : ℝ} (hx : x ∈ I k) : g x = v k x := by
    unfold g
    exact Finset.sum_eq_single_of_mem k hk (fun i _ hi => hv i x (fun h => hi (huniq h hx)))
  refine ⟨g,?_,?_,?_⟩
  · exact ContDiff.sum (fun k _ => (hζ k).mul (contDiff_id.sub contDiff_const))
  · intro x
    by_cases hm : x ∈ ⋃ k ∈ J, I k
    · obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hm
      have hp : 0 ≤ x - L k := sub_nonneg.mpr hx.1.le
      have hw : L (k+1) - L k = 1/d := by
        simp [L,add_div]
      rw [hg hk hx]
      unfold v
      rw [abs_of_nonneg (mul_nonneg (hb k x).1 hp)]
      exact (mul_le_of_le_one_left hp (hb k x).2).trans
        ((sub_le_sub hx.2.le (le_refl (L k))).trans_eq hw)
    · have hh : g x = 0 := Finset.sum_eq_zero fun k hk =>
        hv k x fun h => hm (mem_iUnion₂.mpr ⟨k,hk,h⟩)
      rw [hh,abs_zero]
      exact div_nonneg zero_le_one hd.le
  · intro x hx
    obtain ⟨k,hk,hi⟩ := mem_iUnion₂.mp (hJ hx)
    have hc : x ∈ C k := ⟨hx,hi.1.le,hi.2.le⟩
    have hnear : g =ᶠ[𝓝 x] fun y => y - L k := by
      filter_upwards [isOpen_Ioo.mem_nhds hi, he k x hc] with y hy hζy
      rw [hg hk hy]
      unfold v
      rw [hζy,one_mul]
    exact (((hasDerivAt_id' x).sub_const (L k)).congr_of_eventuallyEq hnear).deriv

theorem masks (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∃ (S : Set ℝ) (h p : ℕ → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (h j)) ∧
      (∀ j t, |h j t| ≤ 1 / ((j : ℝ) + 1)) ∧
      (∀ j t, t ∈ S → deriv (h j) t = 1) ∧
      (∀ j, ContDiff ℝ ∞ (p j)) ∧
      (∀ j t, p j t ∈ Icc (0:ℝ) 1) ∧
      (∀ j t, t ∉ Ioo a b → p j t = 0) ∧
      (∀ j, (∫ t in a..b, 1 - p j t) ≤ δ) ∧
      (∀ t, t ∉ S → ∀ᶠ j in atTop, p j t = 0) := by
  obtain ⟨S,p,hS,hq,hp⟩ := compact_mask a b δ hab hδ
  choose h h₁ h₂ h₃ using small_sawtooth hS hq
  exact ⟨S,h,p,h₁,h₂,h₃,hp⟩

end Milton.P11
