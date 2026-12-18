import Milton.P9.PeriodLift
import Milton.P9.CompactMoments

/-!
# Joining the central body and the crossing stresses

The crossing stresses lie in a shifted period. Lower end loads cancel
in the common coordinates and upper end loads cancel after one lattice
step. Their change of first moment gives the prescribed macroscopic stress.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {L : Lattice d} {a : X d} {H : V d} {σ τ : Field d}
  {g : X d → X d} {f : Fin d → X d → X d}

theorem wrap_step (L : Lattice d) (i : Fin d) (x : X d) :
    wrap L (x + periodStep L i) = wrap L x := by
  have he : (Pi.single i (1:ℝ) : X d) =
      (fun j => ((Pi.single i (1:ℤ) : Fin d → ℤ) j : ℝ)) := by
    ext j
    simp [Pi.single_apply]
  rw [periodStep,he,wrap_add]

theorem lift_step {E : Type} [Zero E] {u : X d → E} {i : Fin d}
    (hs : Function.support u ⊆ openPeriod L)
    (ht : ∀ x ∈ Function.support u, x + periodStep L i ∈ shifted L a) (x : X d) :
    u (a + wrap L (x-a) - periodStep L i) = u (wrap L x) := by
  have h₁ : Function.support u ⊆ shifted L (a - periodStep L i) := by
    intro y hy
    have h : y + periodStep L i - a ∈ openPeriod L := ht y hy
    rwa [show y + periodStep L i - a = y - (a - periodStep L i) by abel] at h
  have h₂ : Function.support u ⊆ shifted L 0 := by rwa [shifted_zero]
  have h := congrFun (lift_identical h₁ h₂) x
  rw [lift,lift,sub_zero,zero_add,show x - (a - periodStep L i) =
    (x - a) + periodStep L i by abel,wrap_step,sub_add_eq_add_sub] at h
  exact h

theorem moment_integrable (hg : Continuous g) (hc : HasCompactSupport g) (j k : Fin d) :
    Integrable (fun x => x k * g x j) :=
  ((continuous_apply k).mul ((continuous_apply j).comp hg)).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun v : X d => v j) rfl).mul_left

theorem moment_translate (hg : Continuous g) (hc : HasCompactSupport g)
    (b : X d) (j k : Fin d) :
    Integrable (fun x => x k * g (x-b) j) ∧
    (∫ x, x k * g (x-b) j) = (∫ x, x k * g x j) + b k * (∫ x, g x j) := by
  let u := fun x : X d => x k * g x j + b k * g x j
  have hi := moment_integrable hg hc j k
  have hj : Integrable (fun x => b k * g x j) :=
    ((show Continuous (fun x => g x j) from (continuous_apply j).comp hg).integrable_of_hasCompactSupport
      (μ := volume) (hc.comp_left (g := fun v : X d => v j) rfl)).const_mul (b k)
  have he : (fun x => x k * g (x-b) j) = fun x => u (x + -b) := by
    funext x
    simp only [u,← sub_eq_add_neg, Pi.sub_apply]
    ring
  rw [he]
  have hu : Integrable u := hi.add hj
  have hu' := (measurePreserving_add_right volume (-b)).integrable_comp_of_integrable hu
  refine ⟨hu',?_⟩
  rw [integral_add_right_eq_self u]
  unfold u
  rw [integral_add hi hj,integral_const_mul]

theorem compact_of_openPeriod {E : Type} [Zero E] {u : X d → E}
    (hs : tsupport u ⊆ openPeriod L) : HasCompactSupport u :=
  compact_of_shifted (L := L) (a := 0) (by rwa [shifted_zero]) (isClosed_tsupport _)

namespace Joint

theorem central_shift (h : Joint L a H σ τ g f) : tsupport σ ⊆ shifted L 0 := by
  rw [shifted_zero]
  exact h.central_support

theorem div (h : Joint L a H σ τ g f) (x : X d) :
    divStress (fun y => lift L 0 σ y + lift L a τ y) x = 0 := by
  have hg : g (a + wrap L (x-a)) = g (wrap L x) := by
    have h₁ := (subset_tsupport g).trans (h.common_support.trans inter_subset_right)
    have h₂ : Function.support g ⊆ shifted L 0 := by
      rw [shifted_zero]
      exact (subset_tsupport g).trans (h.common_support.trans inter_subset_left)
    simpa only [lift,zero_add,sub_zero] using congrFun (lift_identical h₁ h₂) x
  have hf (i : Fin d) : f i (a + wrap L (x-a) - periodStep L i) = f i (wrap L x) :=
    lift_step ((subset_tsupport _).trans (h.upper_support i))
      (fun y hy => h.upper_shift i y (subset_tsupport _ hy)) x
  rw [divStress_add (lift_smooth h.central h.central_shift)
      (lift_smooth h.network h.network_support),
    lift_div h.central h.central_shift,lift_div h.network h.network_support,
    zero_add,sub_zero,h.div_central,h.div_network,hg]
  simp_rw [hf]
  abel

theorem integral (h : Joint L a H σ τ g f) :
    (∫ x, σ x) + (∫ x, τ x) = volume.real (openPeriod L) • H := by
  have hcσ := compact_of_openPeriod h.central_support
  have hcτ : HasCompactSupport τ := compact_of_shifted h.network_support (isClosed_tsupport _)
  have hcg := compact_of_openPeriod (L := L) (h.common_support.trans inter_subset_left)
  have hcf (i : Fin d) := compact_of_openPeriod (h.upper_support i)
  ext ⟨j,k⟩
  change (∫ x, σ x).val (j,k) + (∫ x, τ x).val (j,k) =
    volume.real (openPeriod L) * H.val (j,k)
  have hi := moment_integrable h.common hcg j k
  have ht (i : Fin d) := moment_translate (h.upper i) (hcf i) (periodStep L i) j k
  have hs := compact_div_moment h.central hcσ j k
  have hr := compact_div_moment h.network hcτ j k
  have hf (i : Fin d) (_ : i ∈ Finset.univ) := moment_integrable (h.upper i) (hcf i) j k
  have htf (i : Fin d) (_ : i ∈ Finset.univ) := (ht i).1
  simp only [h.div_central,Pi.add_apply,Finset.sum_apply,mul_add,Finset.mul_sum] at hs
  rw [integral_add hi (integrable_finsetSum _ hf),integral_finsetSum _ hf] at hs
  simp only [h.div_network,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,mul_sub,
    mul_neg,Finset.mul_sum] at hr
  have hi' : Integrable (fun x => -(x k * g x j)) := hi.neg
  rw [integral_sub hi' (integrable_finsetSum _ htf),integral_neg,integral_finsetSum _ htf] at hr
  simp_rw [fun i => (ht i).2] at hr
  rw [Finset.sum_add_distrib,h.flux] at hr
  linarith only [hr,hs]

theorem stress (h : Joint L a H σ τ g f) :
    let y := fun x => lift L 0 σ x + lift L a τ x
    ContDiff ℝ ∞ y ∧ periodic L y ∧ (∫ x, y x ∂periodMeasure L) = H ∧
      ∀ x i, divStress y x i = 0 := by
  have hs := lift_smooth h.central h.central_shift
  have ht := lift_smooth h.network h.network_support
  refine ⟨hs.add ht,fun n x => by simp only [lift_periodic _ _ _ n x],?_,
    fun x i => congrFun (h.div x) i⟩
  rw [integral_add (integrable_period_continuous L hs.continuous)
    (integrable_period_continuous L ht.continuous),
    lift_integral ((subset_tsupport _).trans h.central_shift),
    lift_integral ((subset_tsupport _).trans h.network_support),← smul_add,h.integral,
    inv_smul_smul₀ (measureReal_openPeriod_pos L).ne']

end Joint
end Milton.P9
