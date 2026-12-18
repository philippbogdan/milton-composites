import Milton.P9.Packets
import Milton.P9.SweepBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two packets of signed end loads

A finite linear combination of unit masses has the prescribed virtual
centroid at both ends. The upper packet uses the opposite force, so both
resultants and both couples cancel, even if some weights are negative.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

namespace Spokes

variable {d : ℕ} {ι : Type} [Fintype ι] {o : ι → X d} {r : ι → ℝ}
  {P : ι → X d → ℝ} {z : X d} {K : Set (X d)} {C : ℝ}

def blend (r : ι → ℝ) (P : ι → X d → ℝ) (x : X d) : ℝ :=
  ∑ j, r j * P j x

theorem blend_integral (hs : ∀ j, ContDiff ℝ ∞ (P j))
    (hc : ∀ j, HasCompactSupport (P j)) (r : ι → ℝ)
    {f : X d → ℝ} (hf : Continuous f) :
    (∫ x, f x * blend r P x) = ∑ j, r j * ∫ x, f x * P j x := by
  have h (j : ι) (_ : j ∈ Finset.univ) : Integrable (fun x => r j * (f x * P j x)) :=
    ((hf.mul (hs j).continuous).integrable_of_hasCompactSupport (hc j).mul_left).const_mul _
  have he (x) : f x * blend r P x = ∑ j, r j * (f x * P j x) := by
    rw [blend,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ h]
  simp_rw [integral_const_mul]

theorem blend_packet (hs : ∀ j, ContDiff ℝ ∞ (P j))
    (hc : ∀ j, HasCompactSupport (P j)) (hk : ∀ j, tsupport (P j) ⊆ K)
    (hb : ∀ j x, |P j x| ≤ C) (hm : ∀ j, (∫ x, P j x) = 1)
    (hf : ∀ j k, (∫ x, x k * P j x) = o j k)
    (hr : (∑ j, r j) = 1) (hz : (∑ j, r j • o j) = z) (v : X d) :
    Packet K (1 + (∑ j, |r j| * C) * ‖v‖) z v (fun x => blend r P x • v) := by
  have hsupp : tsupport (fun x => blend r P x • v) ⊆ ⋃ j, tsupport (P j) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
    intro x hx
    by_contra he
    apply hx
    have hzero : blend r P x = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [image_eq_zero_of_notMem_tsupport (f := P j)
        (fun h => he (mem_iUnion.mpr ⟨j,h⟩)),mul_zero]
    change blend r P x • v = 0
    rw [hzero,zero_smul]
  have h0 : (∫ x, blend r P x) = 1 := by
    have h := blend_integral hs hc r (f := fun _ => 1) continuous_const
    simpa only [one_mul,hm,mul_one,hr] using h
  have h1 (k : Fin d) : (∫ x, x k * blend r P x) = z k := by
    rw [blend_integral hs hc r (continuous_apply k),← hz,Finset.sum_apply]
    simp only [hf,Pi.smul_apply,smul_eq_mul]
  have h2 (j k : Fin d) : (∫ x, x j * (blend r P x • v) k) = z j * v k := by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc]
    rw [integral_mul_const,h1]
  refine ⟨?_,?_,hsupp.trans (iUnion_subset hk),?_,?_,fun j k => by rw [h2,h2]⟩
  · exact (ContDiff.sum (fun j _ => contDiff_const.mul (hs j))).smul contDiff_const
  · exact (isCompact_iUnion (fun j => (hc j).isCompact)).of_isClosed_subset
      (isClosed_tsupport _) hsupp
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    have ha : |blend r P x| ≤ ∑ j, |r j| * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb j x) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  · rw [integral_smul_const,h0,one_smul]

end Spokes
open Spokes

theorem spoke_packet {d : ℕ} {i : Fin d} {p : ℝ → ℝ} {w b B C ε : ℝ} {hb : 0 < b}
    (hC : 0 < C) {m : X d} {hm : m i = 1}
    {o : Option (Fin d) → X d} {σ : Option (Fin d) → Field d}
    {P Q : Option (Fin d) → X d → ℝ} {g : Option (Fin d) → X d → X d}
    (h : ∀ j, Sweep i p w b hb B C ε (o j) m m hm hm 1 1 (σ j) (P j) (Q j) (g j))
    {K T : Set (X d)} (hk : ∀ j, slab i (o j) w B (-6) (-3) ⊆ K)
    (ht : ∀ j, slab i (o j) w B 3 6 ⊆ T)
    {r : Option (Fin d) → ℝ} (hr : (∑ j, r j) = 1)
    {z : X d} (hz : (∑ j, r j • o j) = z) (t : ℝ) :
    ∃ (A : ℝ) (f f' : X d → X d), 0 < A ∧
      Packet K A z (t • m) f ∧ Packet T A z (-(t • m)) f' ∧
      ∀ x, (∑ j, (t*r j) • divStress (σ j) x) = f x + f' x := by
  have hp := blend_packet (fun j => (h j).lower) (fun j => (h j).lower_compact)
    (fun j => (h j).lower_support.trans (hk j)) (fun j => (h j).lower_bound)
    (fun j => (h j).lower_mass) (fun j => (h j).lower_moment) hr hz (t • m)
  have hq := blend_packet (fun j => (h j).upper) (fun j => (h j).upper_compact)
    (fun j => (h j).upper_support.trans (ht j)) (fun j => (h j).upper_bound)
    (fun j => (h j).upper_mass) (fun j => (h j).upper_moment) hr hz (-(t • m))
  rw [norm_neg] at hq
  refine ⟨_,_,_,?_,hp,hq,fun x => ?_⟩
  · positivity
  · funext k
    simp only [blend,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,
      Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h j).div,(h j).straight rfl rfl x,add_zero,one_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

end Milton.P9
