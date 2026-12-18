import Milton.P9.SpokePlacement
import Mathlib.Tactic.Ring

/-!
# Signed forces at the vertices of a translated simplex

One origin and d coordinate displacements represent any prescribed
centroid. The coefficients can have either sign. No estimate on their
size is needed until the contact geometry has been fixed.
-/

noncomputable section
namespace Milton.P9.Spokes
open Milton.Elastic
variable {d : ℕ} {h : ℝ} {u v : Option (Fin d)}

def offset : Option (Fin d) → X d
  | none => 0
  | some j => Pi.single j 1

def point (z : X d) (h : ℝ) (j : Option (Fin d)) : X d := z + h • offset j

theorem offset_injective : Function.Injective (offset (d := d)) := by
  rintro (_|i) (_|j) he
  · rfl
  · have he' := congrFun he j
    simp [offset] at he'
  · have he' := congrFun he i
    simp [offset] at he'
  by_cases hij : i = j
  · exact congrArg some hij
  · have he' := congrFun he i
    simp [offset,Pi.single_eq_of_ne hij] at he'

theorem point_injective (z : X d) (hh : h ≠ 0) : Function.Injective (point z h) := by
  intro u v he
  exact offset_injective ((smul_right_injective _ hh) (add_left_cancel he))

def weight (z y : X d) (h : ℝ) : Option (Fin d) → ℝ
  | none => 1 - ∑ k, (y k - z k)/h
  | some j => (y j - z j)/h

theorem weight_sum (z y : X d) (h : ℝ) :
    ∑ j, weight z y h j = 1 := by
  rw [Fintype.sum_option]
  simp only [weight]
  ring

theorem weighted_point (z y : X d) (hh : h ≠ 0) :
    (∑ j, weight z y h j • point z h j) = y := by
  funext k
  simp only [Finset.sum_apply,point,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,
    Finset.sum_add_distrib,← Finset.sum_mul,weight_sum,one_mul]
  rw [Fintype.sum_option]
  simp only [offset,Pi.zero_apply,mul_zero,zero_add,weight]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same,mul_one,div_mul_cancel₀ _ hh]
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne (Ne.symm hj),mul_zero,mul_zero]
  · exact fun hk => (hk (Finset.mem_univ _)).elim

end Milton.P9.Spokes

namespace Milton.P9
open Milton.Elastic Set Spokes

theorem spoke_weights {d : ℕ} (hd : 3 ≤ d) {ι : Type} [Fintype ι] {U S : Set (X d)}
    (hu : IsOpen U) (hn : U.Nonempty) (hs : SegmentFamily S) (C : ι → X d) :
    ∃ (o : ι × Option (Fin d) → X d) (t : ι → Option (Fin d) → ℝ),
      Function.Injective o ∧ (∀ j, o j ∈ U \ S) ∧ (∀ i, (∑ j, t i j) = 1) ∧
        ∀ i, (∑ j, t i j • o (i,j)) = C i := by
  obtain ⟨V,hV,hopen,hne⟩ := avoid hd hu hn hs
  obtain ⟨b,hb,hi⟩ := Spokes.distinct (ι := ι) hd hopen hne
  obtain ⟨h,hpos,hp,hm⟩ := perturb hopen hb hi offset_injective
  exact ⟨fun j => point (b j.1) h j.2,fun i => weight (b i) (C i) h,
    hp,fun j => hV (hm j),fun _ => weight_sum _ _ _,fun _ => weighted_point _ _ hpos.ne'⟩

end Milton.P9
