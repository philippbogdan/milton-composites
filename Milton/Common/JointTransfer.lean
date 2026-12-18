import Milton.Common.Chord
import Milton.Common.SupBound

/-!
# Transport of force and first moments through an overlap

An arbitrary vector load can be replaced, for the purpose of balancing
another joint, by a single bump and its first derivatives. This replacement
preserves the full matrix of first moments. Its uniform bound depends on
the overlap and the original bounded carrier.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Transfer
variable {d : ℕ} {ρ : X d → ℝ} {f : X d → X d} {K : Set (X d)}

def first (f : X d → X d) (i : Fin d) := ∫ x, x i • f x

def center (ρ : X d → ℝ) (i : Fin d) := ∫ x, x i * ρ x

def coefficient (ρ : X d → ℝ) (f : X d → X d) (i : Fin d) :=
  center ρ i • (∫ x, f x) - first f i

def load (ρ : X d → ℝ) (f : X d → X d) (x : X d) : X d :=
  ρ x • (∫ y, f y) + ∑ i, partialX i ρ x • coefficient ρ f i

theorem first_apply (hf : Continuous f) (hc : HasCompactSupport f) (i j : Fin d) :
    first f i j = ∫ x, x i * f x j := by
  let P : X d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h : Integrable (fun x => x i • f x) :=
    ((continuous_apply i).smul hf).integrable_of_hasCompactSupport
      (hc.smul_left (f := fun x => x i))
  exact (P.integral_comp_comm h).symm

theorem smooth (hρ : ContDiff ℝ ∞ ρ) (f : X d → X d) :
    ContDiff ℝ ∞ (load ρ f) := by
  unfold load
  exact (hρ.smul contDiff_const).add (ContDiff.sum fun i _ =>
    (partialX_contDiff hρ i).smul contDiff_const)

theorem support (ρ : X d → ℝ) (f : X d → X d) :
    tsupport (load ρ f) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have h0 := image_eq_zero_of_notMem_tsupport h
  have hd (i : Fin d) : partialX i ρ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hh => h (tsupport_partialX_subset i ρ hh))
  exact hx (by simp [load,h0,hd])

theorem integral (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (f : X d → X d) {ψ : X d → ℝ} (hψ : Continuous ψ) :
    (∫ x, ψ x • load ρ f x) =
      (∫ x, ψ x * ρ x) • (∫ x, f x) +
      ∑ i, (∫ x, ψ x * partialX i ρ x) • coefficient ρ f i := by
  have hi : Integrable (fun x => (ψ x * ρ x) • (∫ y, f y)) :=
    ((hψ.mul hρ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := ψ))).smul_const _
  let t := fun (i : Fin d) (x : X d) => (ψ x * partialX i ρ x) • coefficient ρ f i
  have ht (i) (_ : i ∈ Finset.univ) : Integrable (t i) :=
    ((hψ.mul (partialX_contDiff hρ i).continuous).integrable_of_hasCompactSupport
      ((compact_partialX hc i).mul_left (f := ψ))).smul_const _
  simp only [load,smul_add,Finset.smul_sum,smul_smul]
  rw [integral_add hi (integrable_finsetSum _ ht), integral_finsetSum _ ht]
  simp only [t,integral_smul_const]

theorem force (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hm : (∫ x, ρ x) = 1)
    (f : X d → X d) : (∫ x, load ρ f x) = ∫ x, f x := by
  simpa only [one_smul,one_mul,integral_partialX_compact hρ hc,hm,zero_smul,
    Finset.sum_const_zero,add_zero] using integral hρ hc f
      (continuous_const (y := (1:ℝ)))

theorem moments (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hm : (∫ x, ρ x) = 1)
    (f : X d → X d) (i : Fin d) : first (load ρ f) i = first f i := by
  unfold first
  rw [integral hρ hc f (continuous_apply i)]
  simp only [Chord.first_derivative_moment hρ hc hm,neg_smul,ite_smul,one_smul,zero_smul,
    Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact sub_sub_cancel (center ρ i • ∫ x, f x) (first f i)

abbrev Input (K : Set (X d)) := {u : ℝ × (X d → X d) //
  0 ≤ u.1 ∧ tsupport u.2 ⊆ K ∧ ∀ x, ‖u.2 x‖ ≤ u.1}

def size (u : Input K) := u.val.1

theorem weighted_bound (hk : IsCompact K) (S : Set (X d)) {a : X d → ℝ} (ha : Continuous a) :
    SupBound S (@size d K) (fun u _ => ∫ x, a x • u.val.2 x) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max A 0 * volume.real K,mul_nonneg (le_max_right _ _) measureReal_nonneg,
    fun u _ _ => ?_⟩
  have he : (∫ x in K, a x • u.val.2 x) = ∫ x, a x • u.val.2 x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 : u.val.2 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (u.property.2.1 h))
    rw [h0,smul_zero]
  dsimp only
  rw [← he, mul_right_comm (max A 0) (volume.real K) _]
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro x hx
  rw [norm_smul]
  exact mul_le_mul ((hA x hx).trans (le_max_left _ _)) (u.property.2.2 x)
    (norm_nonneg _) (le_max_right _ _)

theorem force_bound (hk : IsCompact K) (S : Set (X d)) :
    SupBound S (@size d K) (fun u _ => ∫ x, u.val.2 x) := by
  simpa only [one_smul] using weighted_bound hk S (continuous_const (y := (1:ℝ)))

theorem coefficient_bound (hk : IsCompact K) (ρ : X d → ℝ) (i : Fin d) :
    SupBound (tsupport ρ) (@size d K) (fun u _ => coefficient ρ u.val.2 i) := by
  unfold coefficient first
  apply SupBound.sub
  · exact (force_bound hk (tsupport ρ)).smul_left (norm_nonneg (center ρ i)) (fun _ _ => le_rfl)
  · exact weighted_bound hk (tsupport ρ) (continuous_apply i)

theorem bound (hk : IsCompact K) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    SupBound univ (@size d K) (fun u => load ρ u.val.2) := by
  have hs : IsCompact (tsupport ρ) := hc
  apply SupBound.univ_of_zero (K := tsupport ρ) _ (fun u => u.property.1)
    (fun u x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (support ρ u.val.2 h)))
  unfold load
  apply SupBound.add
  · exact (force_bound hk (tsupport ρ)).smul_compact hs hρ.continuous
  · apply SupBound.sum (f := fun i (u : Input K) x => partialX i ρ x • coefficient ρ u.val.2 i)
    intro i _
    exact (coefficient_bound hk ρ i).smul_compact hs (partialX_contDiff hρ i).continuous

end Transfer

open Transfer in
theorem joint_transfer {d : ℕ} {W K : Set (X d)}
    (ho : IsOpen W) (hn : W.Nonempty) (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 0 ≤ b → ∀ f : X d → X d, ContDiff ℝ ∞ f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ b) →
      ∃ g : X d → X d, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
        (∫ x, g x) = (∫ x, f x) ∧
        (∀ i j, (∫ x, x i * g x j) = (∫ x, x i * f x j)) ∧
        ∀ x, ‖g x‖ ≤ C*b := by
  obtain ⟨ρ,hρ,hc,hs,_,hm⟩ := smooth_unit_bump ho hn
  obtain ⟨C,hC,h⟩ := Transfer.bound hk hρ hc
  refine ⟨C+1,by positivity,fun b hb f hf hsf hbf => ?_⟩
  have hcg : HasCompactSupport (load ρ f) :=
    (show IsCompact (tsupport ρ) from hc).of_isClosed_subset
      (isClosed_tsupport _) (Transfer.support ρ f)
  have hcf : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) hsf
  refine ⟨load ρ f,smooth hρ f,hcg,(Transfer.support ρ f).trans hs,force hρ hc hm f,
    fun i j => ?_,fun x => ?_⟩
  · rw [← first_apply (smooth hρ f).continuous hcg,← first_apply hf.continuous hcf,
      moments hρ hc hm]
  · exact (h ⟨(b,f),hb,hsf,hbf⟩ x trivial).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb)

end Milton.Elastic
