import Milton.Common.ChordStress
import Milton.Common.FiniteL2

/-!
# A uniform L² bound on the chord stress

We average over a fixed compact set of parameters and use a translation
in the spatial variable for each parameter. The constant depends only on
the body and the bump, hence works with arbitrarily many disjoint loads.
-/

noncomputable section
namespace Milton.Elastic.Chord.Domain
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {ρ : X d → ℝ} (D : Domain d)

def bodyMass := volume.restrict (closure D.U)

instance finite_bodyMass : IsFiniteMeasure D.bodyMass :=
  isFiniteMeasure_restrict.mpr D.compact.measure_lt_top.ne

theorem ae_body : ∀ᵐ z ∂D.bodyMass, z ∈ closure D.U :=
  ae_restrict_mem isClosed_closure.measurableSet

abbrev Input := {f : X d → X d // ContDiff ℝ ∞ f ∧ tsupport f ⊆ D.U ∧
  ∀ i j, M f i j = M f j i}

def cost (u : D.Input) := ∫ x, ‖u.val x‖^2

theorem cost_nonneg (u : D.Input) : 0 ≤ D.cost u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem cost_int (u : D.Input) : Integrable (fun x => ‖u.val x‖ ^ 2) := by
  apply (u.property.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
  exact (D.compact_support u.property.2.1).comp_left (g := fun x : X d => ‖x‖ ^ 2) (by simp)

theorem shifted_le (u : D.Input) (j : Fin d) (s : X d) :
    (∫ z, (u.val (z + s) j)^2 ∂D.bodyMass) ≤ D.cost u := by
  have hi : Integrable (fun z => ‖u.val (z+s)‖^2) :=
    (D.cost_int u).comp_add_right s
  calc
    _ ≤ ∫ z, ‖u.val (z+s)‖^2 ∂D.bodyMass := by
      apply integral_mono _ hi.restrict
      · intro z
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
        exact norm_le_pi_norm _ _
      · exact integrable_of_compact_carrier D.compact D.ae_body
          (((continuous_apply j).comp (u.property.1.continuous.comp
            (continuous_id.add continuous_const))).pow 2)
    _ ≤ ∫ z, ‖u.val (z+s)‖^2 := setIntegral_le_integral hi
      (Eventually.of_forall fun _ => sq_nonneg _)
    _ = D.cost u := integral_add_right_eq_self (fun x => ‖u.val x‖^2) s

theorem shifted_bound (j : Fin d) :
    L2Bound (D.bodyMass.prod D.refMeasure) D.cost
      (fun u p => u.val (p.1 + (1-p.2.2) • p.2.1) j) := by
  refine ⟨D.refMeasure.real univ,measureReal_nonneg,fun u => ?_⟩
  have hc : Continuous (fun p : X d × X d × ℝ => u.val (p.1 + (1-p.2.2) • p.2.1) j) :=
    (continuous_apply j).comp (u.property.1.continuous.comp (by fun_prop))
  have hi : Integrable (fun p : X d × X d × ℝ => (u.val (p.1 + (1-p.2.2) • p.2.1) j)^2)
      (D.bodyMass.prod D.refMeasure) :=
    integrable_of_compact_carrier (D.compact.prod D.compact_params)
    (ae_prod_mem_of_mem D.ae_body D.ae_params) (hc.pow 2)
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi, ?_⟩
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (D.cost u))
    (fun p => D.shifted_le u j ((1-p.2) • p.1))).trans ?_
  rw [integral_const, smul_eq_mul]

theorem B_bound (hρ : ContDiff ℝ ∞ ρ) (i j : Fin d) :
    L2Bound D.bodyMass D.cost (fun u => D.B u.val ρ i j) := by
  let g (r : Fin d) (p : X d × X d × ℝ) := partialX r ρ (p.1-p.2.2 • p.2.1)
  let w (r : Fin d) (u : D.Input) (p : X d × X d × ℝ) :=
    g r p * u.val (p.1 + (1-p.2.2) • p.2.1) r
  have hk := D.compact.prod D.compact_params
  have hm := ae_prod_mem_of_mem D.ae_body D.ae_params
  have hw (r : Fin d) : L2Bound (D.bodyMass.prod D.refMeasure) D.cost (w r) :=
    (D.shifted_bound r).mul_compact hk hm
      (g := g r) ((partialX_contDiff hρ r).continuous.comp (by fun_prop))
  have hb := ((L2Bound.sum Finset.univ (f := w) (fun r _ => hw r)).mul_compact hk hm
    (g := fun p => p.2.1 i * p.2.1 j) (by fun_prop)).integrate
  convert hb using 1
  funext u z
  apply integral_congr_ae
  filter_upwards with p
  unfold integrand F
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem coord_bound (j : Fin d) :
    L2Bound (D.bodyMass.prod D.bodyMass) D.cost
      (fun u p => u.val p.2 j) := by
  refine ⟨D.bodyMass.real univ,measureReal_nonneg,fun u => ?_⟩
  have hc : Continuous (fun p : X d × X d => u.val p.2 j) :=
    (continuous_apply j).comp (u.property.1.continuous.comp continuous_snd)
  have hi : Integrable (fun p : X d × X d => (u.val p.2 j)^2) (D.bodyMass.prod D.bodyMass) :=
    integrable_of_compact_carrier (D.compact.prod D.compact)
    (ae_prod_mem_of_mem D.ae_body D.ae_body) (hc.pow 2)
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi, ?_⟩
  rw [integral_prod _ hi]
  change (∫ _x, ∫ y, (u.val y j)^2 ∂D.bodyMass ∂D.bodyMass) ≤ _
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using D.shifted_le u j 0) measureReal_nonneg

theorem M_bound (hρ : ContDiff ℝ ∞ ρ) (i j : Fin d) :
    L2Bound D.bodyMass D.cost (fun u z => M u.val i j * ρ z) := by
  have hb := ((D.coord_bound j).mul_compact (D.compact.prod D.compact)
    (ae_prod_mem_of_mem D.ae_body D.ae_body)
    (g := fun p => ρ p.1 * p.2 i)
    ((hρ.continuous.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))).integrate
  convert hb using 1
  funext u z
  dsimp only
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_comm]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hu : u.val x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (subset_closure (u.property.2.1 h)))
  simp [hu]

theorem correction_bound (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X d → X d, ContDiff ℝ ∞ f → tsupport f ⊆ D.U →
      (∀ i j, M f i j = M f j i) →
      (∫ z, ‖D.correction f ρ z‖^2) ≤ C * (∫ x, ‖f x‖^2) := by
  have he (i j : Fin d) :
      L2Bound D.bodyMass D.cost (fun u => entryFn (D.correction u.val ρ) i j) := by
    have heq (u : D.Input) := D.correction_entry u.property.2.2 ρ i j
    simp_rw [heq]
    exact (D.M_bound hρ i j).sub (D.B_bound hρ i j)
  obtain ⟨C,hC,h⟩ := L2Bound.matrix (A := fun u : D.Input => D.correction u.val ρ) he
  refine ⟨C+1,by positivity,fun f hf hsf hm => ?_⟩
  let u : D.Input := ⟨f,hf,hsf,hm⟩
  refine le_trans ?_ ((h u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (D.cost_nonneg u)))
  apply le_of_eq
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hu : D.correction f ρ z = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hz (subset_closure (D.correction_support hsf hsρ h)))
  simp [u,hu]

end Milton.Elastic.Chord.Domain
