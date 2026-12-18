import Milton.P3.Galerkin
import Milton.P3.Rounding
import Milton.P3.Mask
import Milton.P6.Cell

/-!
The finite trial cost measures the actual L² constitutive discrepancy.
The same fields retain almost the same total cost when a binary mask is
approximated in L¹. The approximation here is after selecting finitely many
continuous fields, so only their individual bounds are needed.
-/

noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6 InnerProductSpace

private theorem scalar_sq (u : H) : ‖u‖ ^ 2 = ∫ x : T, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall (fun _ => real_inner_self_eq_norm_sq _))

private theorem scalar_integrable (u : H) : Integrable (fun x : T => ‖u x‖ ^ 2) := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using Lp.memLp u

private theorem field_sq (v : W) : ‖v‖ ^ 2 = ∫ x : T, ∑ i, ‖v i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ (fun i _ => scalar_integrable (v i))]
  exact Finset.sum_congr rfl fun i _ => scalar_sq (v i)

def defect (A : Set T) [Fact (MeasurableSet A)] (u : Trial) (z : ℂ) : ℝ :=
  ‖fieldLaw z (phase A) (embed u.E) - embed u.J‖

theorem defect_sq (A : Set T) [Fact (MeasurableSet A)] (u : Trial) (z : ℂ) :
    defect A u z ^ 2 =
      ∫ x : T, (1 - bit A x) * u.cost 1 x + bit A x * u.cost z x := by
  let E := embed u.E
  let J := embed u.J
  let R := fieldLaw z (phase A) E - J
  have heq (i : Fin 3) : ∀ᵐ x : T,
      R i x = (if x ∈ A then z else 1) * u.E i x - u.J i x := by
    change ∀ᵐ x : T, (fieldLaw z (phase A) E i - J i) x = _
    filter_upwards [Lp.coeFn_sub (fieldLaw z (phase A) E i) (J i),
        fieldLaw_apply z A E i, embed_apply u.E i, embed_apply u.J i] with x h hl he hj
    change E i x = _ at he
    change J i x = _ at hj
    rw [h, Pi.sub_apply, hl, he, hj]
  change ‖R‖ ^ 2 = _
  rw [field_sq]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr heq] with x hx
  by_cases ha : x ∈ A
  · simp only [bit, ha, ite_true, sub_self, zero_mul, one_mul, zero_add, Trial.cost]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, ite_eq_left ha, norm_sub_rev]
  · simp only [bit, ha, ite_false, sub_zero, one_mul, zero_mul, add_zero, Trial.cost]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, ite_eq_right ha, one_mul, norm_sub_rev]

theorem totalCost_bit (D : Finset Reading) (u : Reading → Trial)
    (A : Set T) [Fact (MeasurableSet A)] :
    totalCost D u (bit A) = ∑ r ∈ D, defect A (u r) r.1 ^ 2 := by
  exact Finset.sum_congr rfl fun r _ => (defect_sq A (u r) r.1).symm

/-- An L¹ mask can replace a given binary material in any strict finite test. -/
theorem approx_totalCost (D : Finset Reading) (u : Reading → Trial)
    {A : Set T} (ha : MeasurableSet A) {ε : ℝ} (h : totalCost D u (bit A) < ε) :
    ∃ p : C(T, ℂ), Mask (volume.real A) p ∧
      totalCost D u (fun x => (p x).re) < ε := by
  let g : C(T, ℝ) := ⟨_,diff_cont D u⟩
  let b := ‖g‖ + 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p,hp,hclose⟩ := mask_approx ha (div_pos (sub_pos.mpr h) hb)
  have hp' : Integrable (fun x => (p x).re * g x) := weight_real p g g.continuous
  have ha' : Integrable (fun x => bit A x * g x) := weight_bit ha g g.continuous
  have hi : Integrable (fun x => |(p x).re - bit A x|) :=
    ((real_int p).sub (bit_integrable ha)).abs
  have hcmp (x : T) :
      (p x).re * g x - bit A x * g x ≤ |(p x).re - bit A x| * b := by
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  have hc : (∫ x : T, (p x).re * g x - bit A x * g x) ≤
      ∫ x : T, |(p x).re - bit A x| * b :=
    integral_mono (hp'.sub ha') (hi.mul_const b) hcmp
  rw [integral_sub hp' ha', integral_mul_const] at hc
  have hd := hc.trans_lt ((lt_div_iff₀ hb).mp hclose)
  refine ⟨p, hp, ?_⟩
  rw [totalCost_eq D u (weight_real p)]
  rw [totalCost_eq D u (weight_bit ha)] at hd
  change (∫ x : T, costBase D u x) + (∫ x : T, (p x).re * g x) < ε
  change (∫ x : T, (p x).re * g x) - (∫ x : T, bit A x * g x) <
    ε - ((∫ x : T, costBase D u x) + ∫ x : T, bit A x * g x) at hd
  linarith only [hd]

end Milton.P3
