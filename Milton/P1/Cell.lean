import Milton.P1.Energy
import Milton.Common.Square

/-!
A single trial for two different uses of the same labels. Using its
assigned labels gives an upper bound for the two-well cost. Testing the
dual block against any compatible field with mean v gives an upper
bound for the signed reading on the same cell.
-/
noncomputable section
namespace Milton.P1
open MeasureTheory Filter Topology Milton.Transport Milton.Planar
open scoped InnerProductSpace Milton.Transport Classical

def join (g h : Field 2 2) : Field 2 4 := ![g 0, g 1, h 0, h 1]

theorem compatible_join {g h : Field 2 2} (hg : Compatible g) (hh : Compatible h) :
    Compatible (join g h) := by
  intro j
  fin_cases j
  · exact hg 0
  · exact hg 1
  · exact hh 0
  · exact hh 1

theorem primal_join (g h : Field 2 2) (x : T 2) :
    fst (total mean (join g h) x) = total u g x := by
  funext j
  fin_cases j <;> rfl

theorem dual_join (g h : Field 2 2) (x : T 2) :
    snd (total mean (join g h) x) = total rotated h x := by
  funext j
  fin_cases j <;> rfl

theorem cell_upper {M : ℝ} (hM : 1 ≤ M) {g h : Field 2 2}
    (hg : Compatible g) (hh : Compatible h) :
    QW (wells (law M) k) mean ≤
      energy square (phase M) u g + energy square (dual M) rotated h + k*f₀ := by
  refine (cell_QW_upper hM (compatible_join hg hh)).trans ?_
  let a : T 2 → ℝ := fun x => phase M (tag square x) (total u g x)
  let b : T 2 → ℝ := fun x => dual M (tag square x) (total rotated h x)
  have ha : Integrable a := int_selected_phase Square.measurable_s M (total_L2 u g)
  have hb : Integrable b := int_selected_dual Square.measurable_s M (total_L2 rotated h)
  have hc := ((Lp.memLp Square.chi).integrable (by norm_num)).const_mul k
  have hle : ∀ᵐ x : T 2, wells (law M) k (total mean (join g h) x) ≤
      a x + b x + k * Square.chi x := by
    filter_upwards [Square.coe_chi] with x hx
    rw [assigned_min]
    have he : assigned M (tag square x) (total mean (join g h) x) =
        a x + b x + k * Square.chi x := by
      rw [assigned, law, primal_join, dual_join, hx]
      by_cases h : x ∈ square <;> simp [a,b,Square.s,tag,h]
    rw [← he]
    cases tag square x
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hsum : Integrable (fun x => a x + b x) := ha.add hb
  have hr : (∫ x : T 2, a x + b x + k * Square.chi x) =
      energy square (phase M) u g + energy square (dual M) rotated h + k*f₀ := by
    rw [integral_add hsum hc, integral_add ha hb, integral_const_mul, Square.integral_chi]
    rfl
  exact (integral_mono_ae (int_wells M (total_L2 mean (join g h))) (hsum.add hc) hle).trans
    (le_of_eq hr)

theorem signed_upper {M : ℝ} (hM : 1 ≤ M) {g h : Field 2 2}
    (hg : Compatible g) (hh : Compatible h) :
    2*omega v rotated +
      (cellPower square (phase M) u - cellPower square (phase M) v + k*f₀) ≤
      energy square (phase M) u g + energy square (dual M) rotated h + k*f₀ := by
  have hp := cell_primal_le hM square u hg
  have hd := cell_complementary hM Square.measurable_s v rotated hh
  linarith only [hp,hd]

end Milton.P1
