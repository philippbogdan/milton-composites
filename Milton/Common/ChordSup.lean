import Milton.Common.SupBound
import Milton.Common.Chord

/-!
# A sup norm estimate for the same symmetric correction

The bound is uniform under arbitrary subdivision. It also lets us use
any fixed number of touching boxes without tracking their individual
volumes when the geometry is fixed before the tilt is chosen.
-/
noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Chord.Domain
variable {d : ℕ} (D : Domain d) {ρ : X d → ℝ}

abbrev BoundedLoad := {v : ℝ × (X d → X d) //
  0 ≤ v.1 ∧ (∀ x, ‖v.2 x‖ ≤ v.1) ∧ tsupport v.2 ⊆ D.U ∧
  ∀ i j, M v.2 i j = M v.2 j i}

def size (u : D.BoundedLoad) := u.val.1

theorem B_sup (hρ : ContDiff ℝ ∞ ρ) (i j : Fin d) :
    SupBound (closure D.U) D.size (fun u => D.B u.val.2 ρ i j) := by
  let K := closure D.U ×ˢ D.params
  let g (r : Fin d) (p : X d × X d × ℝ) := partialX r ρ (p.1-p.2.2 • p.2.1)
  let w (r : Fin d) (u : D.BoundedLoad) (p : X d × X d × ℝ) :=
    g r p * u.val.2 (p.1 + (1-p.2.2) • p.2.1) r
  have hk : IsCompact K := D.compact.prod D.compact_params
  have hu (r : Fin d) : SupBound K D.size
      (fun u p => u.val.2 (p.1 + (1-p.2.2) • p.2.1) r) := by
    refine ⟨1,zero_le_one,fun u p _ => ?_⟩
    rw [one_mul]
    exact (norm_le_pi_norm _ _).trans (u.property.2.1 _)
  have hw (r : Fin d) : SupBound K D.size (w r) :=
    (hu r).mul_compact hk (a := g r)
      ((partialX_contDiff hρ r).continuous.comp (by fun_prop))
  have hb := ((SupBound.sum Finset.univ (f := w) (fun r _ => hw r)).mul_compact hk
    (a := fun p => p.2.1 i * p.2.1 j) (by fun_prop)).integrate D.ae_params
  convert hb using 1
  funext u z
  apply integral_congr_ae
  filter_upwards with p
  unfold integrand F
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem M_sup (hρ : ContDiff ℝ ∞ ρ) (i j : Fin d) :
    SupBound (closure D.U) D.size (fun u z => M u.val.2 i j * ρ z) := by
  have hu : SupBound (closure D.U ×ˢ closure D.U) D.size
      (fun u p => u.val.2 p.2 j) := by
    refine ⟨1,zero_le_one,fun u p _ => ?_⟩
    rw [one_mul]
    exact (norm_le_pi_norm _ _).trans (u.property.2.1 _)
  have hb := (hu.mul_compact (D.compact.prod D.compact)
    (a := fun p => ρ p.1 * p.2 i)
    ((hρ.continuous.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))).integrate
      D.ae_body
  convert hb using 1
  funext u z
  dsimp only
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_comm]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hu : u.val.2 x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (subset_closure (u.property.2.2.1 h)))
  simp [hu]

theorem correction_sup (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ D.U) :
    SupBound univ D.size (fun u => D.correction u.val.2 ρ) := by
  have he (i j : Fin d) :
      SupBound (closure D.U) D.size (fun u => entryFn (D.correction u.val.2 ρ) i j) := by
    have heq (u : D.BoundedLoad) := D.correction_entry u.property.2.2.2 ρ i j
    simp_rw [heq]
    exact (D.M_sup hρ i j).sub (D.B_sup hρ i j)
  have hn (u : D.BoundedLoad) : 0 ≤ D.size u := u.property.1
  refine (SupBound.matrix (A := fun u : D.BoundedLoad => D.correction u.val.2 ρ)
    hn he).univ_of_zero hn ?_
  intro u x hx
  exact image_eq_zero_of_notMem_tsupport
    (fun h => hx (subset_closure (D.correction_support u.property.2.2.1 hsρ h)))

end Chord.Domain

theorem chord_correction_sup {d : ℕ} {U : Set (X d)}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U)
    (hn : U.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 0 ≤ b → ∀ f : X d → X d, ContDiff ℝ ∞ f →
      tsupport f ⊆ U → (∀ x, ‖f x‖ ≤ b) → (∫ x, f x) = 0 →
      (∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ U ∧
        (∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = f x i) ∧
        ∀ x, ‖τ x‖ ≤ C*b := by
  let D : Chord.Domain d := ⟨U,ho,hb.isCompact_closure,hc,hn⟩
  obtain ⟨ρ,hρ,_,hsρ,_,hiρ⟩ := smooth_unit_bump ho hn
  obtain ⟨C,hC,h⟩ := D.correction_sup hρ hsρ
  refine ⟨C+1,by positivity,fun b hb' f hf hsf hbf hzero hm => ?_⟩
  have hsup := D.correction_support hsf hsρ
  refine ⟨D.correction f ρ, D.correction_smooth hf hρ hm, D.compact_support hsup, hsup,
    D.correction_div hf hρ hsf hsρ hzero hiρ hm, fun x => ?_⟩
  exact (h ⟨(b,f),hb',hbf,hsf,hm⟩ x trivial).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb')

end Milton.Elastic
