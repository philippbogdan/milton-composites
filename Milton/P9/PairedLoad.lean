import Milton.P9.SweepBalance
import Milton.P9.Block
import Milton.Common.PhysicalScale

/-!
The two normalized pressures on a tile are averaged, and the far
end is moved back by one period. Translation of the first moment
uses signed densities of unit mass.
-/
noncomputable section
namespace Milton.P9.Pair
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {C u v s : ℝ} {o o' : X d} {P Q : X d → ℝ}

structure Density (o : X d) (C : ℝ) (P : X d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  compact : HasCompactSupport P
  bound : ∀ x, |P x| ≤ C
  mass : (∫ x, P x) = 1
  first : ∀ j, (∫ x, x j * P x) = o j

theorem Density.integrable (hp : Density o C P) : Integrable P :=
  hp.smooth.continuous.integrable_of_hasCompactSupport hp.compact

theorem Density.first_int (hp : Density o C P) (j : Fin d) :
    Integrable (fun x => x j * P x) :=
  ((continuous_apply j).mul hp.smooth.continuous).integrable_of_hasCompactSupport hp.compact.mul_left

def average (P Q : X d → ℝ) (x : X d) : ℝ := (P x + Q x)/2

theorem support_average (P Q : X d → ℝ) :
    tsupport (average P Q) ⊆ tsupport P ∪ tsupport Q := by
  exact (tsupport_comp_subset (g := fun t : ℝ => t/2) (zero_div _) (P+Q)).trans
    (tsupport_add _ _)

theorem Density.average (hp : Density o C P) (hq : Density o' C Q) :
    Density (fun j => (o j + o' j)/2) C (Pair.average P Q) := by
  refine ⟨(hp.smooth.add hq.smooth).div_const 2,
    (hp.compact.add hq.compact).comp_left (g := fun t : ℝ => t/2) (zero_div _),?_,?_,?_⟩
  · intro x
    rw [Pair.average,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [(abs_add_le (P x) (Q x)).trans (add_le_add (hp.bound x) (hq.bound x))]
  · simp only [Pair.average,div_eq_mul_inv]
    rw [integral_mul_const,integral_add hp.integrable hq.integrable,hp.mass,hq.mass]
    norm_num
  · intro j
    simp only [Pair.average,div_eq_mul_inv,← mul_assoc,mul_add]
    rw [integral_mul_const,integral_add (hp.first_int j) (hq.first_int j),hp.first,hq.first]

theorem Density.shift_first (hp : Density o C P) (a : X d) (j : Fin d) :
    (∫ x, x j * P (x+a)) = o j - a j := by
  let f := fun x : X d => x j * P x - a j * P x
  have he : (fun x : X d => x j * P (x+a)) = fun x => f (x+a) := by
    funext x
    simp only [f,Pi.add_apply]
    ring
  rw [he,integral_add_right_eq_self f]
  unfold f
  rw [integral_sub (hp.first_int j) (hp.integrable.const_mul (a j)),integral_const_mul,
    hp.first,hp.mass,mul_one]

theorem Density.tile (hp : Density o C P) (hq : Density o' C Q)
    (i : Fin d) (k : FaceTile M i) (a : X d)
    (he : ∀ j, (o j + o' j)/2 - a j = tileCenter i k s j)
    (hs : ∀ x, x+a ∈ tsupport P ∪ tsupport Q → x ∈ tileSlot i k u v) :
    TileLoad i k u v s C (fun x => Pair.average P Q (x+a)) := by
  have ha := hp.average hq
  refine ⟨ha.smooth.comp (contDiff_id.add contDiff_const),?_,
    fun x => ha.bound _,(integral_add_right_eq_self _ a).trans ha.mass,
    fun j => (ha.shift_first a j).trans (he j)⟩
  intro x hx
  exact hs x (support_average P Q (tsupport_preimage_subset (f := Pair.average P Q)
    (g := fun y => y+a) (by fun_prop) hx))

end Milton.P9.Pair
