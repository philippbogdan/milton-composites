import Milton.Common.StressPrimitive
import Milton.Common.CompactDerivative
import Milton.P8.Work

/-!
# Compact double curl on symmetric stresses

Only antisymmetry within the two index pairs and symmetry under exchange
are needed. Compact support is inherited by differentiation. A double curl
has zero row divergence everywhere and, when compactly supported via its
potential, zero integral on all of physical space.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ}

theorem sym_entries (M : V d) : sym (fun i j => M.val (i,j)) = M := by
  ext ⟨i,j⟩
  change (M.val (i,j) + M.val (j,i)) / 2 = M.val (i,j)
  rw [M.property j i]
  ring

theorem contDiff_of_entry {A : Field d} (hs : ∀ i j, ContDiff ℝ ∞ (entryFn A i j)) :
    ContDiff ℝ ∞ A := by
  let B (x : X d) : Array₂ d := fun i j => (A x).val (i,j)
  have hB : ContDiff ℝ ∞ B := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hs i j
  have he : (Milton.P8.symMap d) ∘ B = A := funext fun x => sym_entries (A x)
  rw [← he]
  exact (Milton.P8.symMap d).contDiff.comp hB

theorem integral_eq_zero_of_entry {A : Field d} (hi : Integrable A)
    (hm : ∀ i j, (∫ x, entryFn A i j x) = 0) : (∫ x, A x) = 0 := by
  ext ⟨i,j⟩
  change coeff i j (∫ x, A x) = 0
  rw [← (coeff i j).integral_comp_comm hi]
  exact hm i j

namespace StressPotential
variable {U : Four d}

/-- The two algebraic symmetries suffice for the double curl. -/
structure Potential (U : Four d) : Prop where
  smooth : ∀ i k j l, ContDiff ℝ ∞ (U i k j l)
  swap : ∀ i k j l, U i k j l = U j l i k
  skew : ∀ i k j l, U i k j l = fun x => -U i k l j x

def twice (U : Four d) (i k j l : Fin d) : Scalar d :=
  partialX k (partialX l (U i k j l))

def curlEntry (U : Four d) (i j : Fin d) : Scalar d :=
  fun x => ∑ k, ∑ l, twice U i k j l x

def curl (U : Four d) : Field d :=
  fun x => sym (fun i j => curlEntry U i j x)

variable (h : Potential U)
include h

theorem twice_smooth (i k j l : Fin d) : ContDiff ℝ ∞ (twice U i k j l) :=
  partialX_contDiff (partialX_contDiff (h.smooth i k j l) l) k

theorem curlEntry_smooth (i j : Fin d) : ContDiff ℝ ∞ (curlEntry U i j) :=
  ContDiff.sum fun k _ => ContDiff.sum fun l _ => twice_smooth h i k j l

theorem curlEntry_symm (i j : Fin d) : curlEntry U i j = curlEntry U j i := by
  funext x
  unfold curlEntry
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  unfold twice
  rw [h.swap i k j l, partialX_comm (h.smooth j l i k)]

theorem curl_entry (i j : Fin d) : entryFn (curl U) i j = curlEntry U i j := by
  funext x
  change (curlEntry U i j x + curlEntry U j i x) / 2 = _
  rw [curlEntry_symm h j i]
  ring

theorem curl_smooth : ContDiff ℝ ∞ (curl U) := by
  apply contDiff_of_entry
  intro i j
  rw [curl_entry h]
  exact curlEntry_smooth h i j

omit h in
private theorem deriv_neg {f : Scalar d} (i : Fin d) :
    partialX i (fun x => -f x) = fun x => -partialX i f x := by
  funext x
  unfold partialX
  rw [fderiv_fun_neg]
  rfl

theorem twice_div_skew (i k j l : Fin d) (x : X d) :
    partialX j (twice U i k j l) x = -partialX l (twice U i k l j) x := by
  unfold twice
  rw [partialX_comm (partialX_contDiff (h.smooth i k j l) l) j k,
      partialX_comm (partialX_contDiff (h.smooth i k l j) j) l k]
  rw [show partialX j (partialX l (U i k j l)) = partialX l (partialX j (U i k j l)) from
    funext fun z => partialX_comm (h.smooth i k j l) j l z]
  rw [h.skew i k j l, deriv_neg, deriv_neg, deriv_neg]

theorem curl_div (x : X d) (i : Fin d) :
    ∑ j, partialX j (entryFn (curl U) i j) x = 0 := by
  have he (j : Fin d) : partialX j (entryFn (curl U) i j) x =
      ∑ k, ∑ l, partialX j (twice U i k j l) x := by
    rw [curl_entry h]
    unfold curlEntry
    rw [partialX_sum Finset.univ
      (u := fun k z => ∑ l, twice U i k j l z)
      (fun k _ => ContDiff.sum fun l _ => twice_smooth h i k j l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact partialX_sum _ (u := fun l => twice U i k j l) (fun l _ => twice_smooth h i k j l) j x
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have ha : (∑ j, ∑ l, partialX j (twice U i k j l) x) =
      -(∑ j, ∑ l, partialX j (twice U i k j l) x) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => twice_div_skew h i k j l x
  linarith

omit h in
theorem curl_support {K : Set (X d)} (hk : IsClosed K)
    (hc : ∀ i k j l, tsupport (U i k j l) ⊆ K) : tsupport (curl U) ⊆ K := by
  refine closure_minimal ?_ hk
  intro x hx
  by_contra hK
  apply hx
  have hz (i j : Fin d) : curlEntry U i j x = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_contra he
    exact hK (hc i k j l (tsupport_partialX_subset l _
      (tsupport_partialX_subset k _ (subset_tsupport _ he))))
  simp [curl, hz, show (fun (_ _ : Fin d) => (0 : ℝ)) = (0 : Array₂ d) from rfl, Milton.P8.sym_zero]

theorem curl_mean {K : Set (X d)} (hk : IsCompact K)
    (hc : ∀ i k j l, tsupport (U i k j l) ⊆ K) : (∫ x, curl U x) = 0 := by
  have hcs : HasCompactSupport (curl U) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (curl_support hk.isClosed hc)
  apply integral_eq_zero_of_entry ((curl_smooth h).continuous.integrable_of_hasCompactSupport hcs)
  intro i j
  rw [curl_entry h]
  have hc' (k l : Fin d) : HasCompactSupport (U i k j l) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (hc i k j l)
  have hi (k l : Fin d) : Integrable (twice U i k j l) :=
    (twice_smooth h i k j l).continuous.integrable_of_hasCompactSupport
      (compact_partialX (compact_partialX (hc' k l) l) k)
  unfold curlEntry
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi k l))]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => hi k l)]
  exact Finset.sum_eq_zero fun l _ =>
    integral_partialX_compact (partialX_contDiff (h.smooth i k j l) l)
      (compact_partialX (hc' k l) l) k

end StressPotential
end Milton.Elastic
