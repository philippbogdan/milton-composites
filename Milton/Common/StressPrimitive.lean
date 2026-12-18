import Milton.Common.PeriodicPrimitive

/-!
# Potentials for periodic symmetric stresses

Each row has a skew potential. Applying the same operation in the
other index gives a tensor skew in each pair and symmetric under pair
exchange. Its first contraction is the skew potential and its double
contraction is the original stress.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {A : Field d}

/-- Scalar components of a stress field. -/
def entryFn (A : Field d) (i j : Fin d) : X d → ℝ := fun x => (A x).val (i,j)

theorem entryFn_symm (A : Field d) (i j : Fin d) : entryFn A i j = entryFn A j i :=
  funext fun x => (A x).property i j

/-- Classical mean-zero periodic symmetric equilibrium stress. -/
structure SmoothEquilibrium (L : Lattice d) (A : Field d) : Prop where
  smooth : ContDiff ℝ ∞ A
  per : periodic L A
  mean : (∫ x, A x ∂periodMeasure L) = 0
  div : ∀ x i, ∑ j, partialX j (entryFn A i j) x = 0

namespace SmoothEquilibrium

theorem entry_smooth (h : SmoothEquilibrium L A) (i j : Fin d) :
    ContDiff ℝ ∞ (entryFn A i j) :=
  contDiff_coeff h.smooth i j

theorem entry_per (h : SmoothEquilibrium L A) (i j : Fin d) :
    periodic L (entryFn A i j) :=
  fun n x => congrArg (coeff i j) (h.per n x)

theorem entry_mean (h : SmoothEquilibrium L A) (i j : Fin d) :
    (∫ x, entryFn A i j x ∂periodMeasure L) = 0 := by
  change (∫ x, coeff i j (A x) ∂periodMeasure L) = 0
  rw [(coeff i j).integral_comp_comm (integrable_period_continuous L h.smooth.continuous),
    h.mean, map_zero]

end SmoothEquilibrium

namespace StressPotential

abbrev Scalar (d : ℕ) := X d → ℝ
abbrev Four (d : ℕ) := Fin d → Fin d → Fin d → Fin d → Scalar d

/-- The skew potential of a solenoidal vector. -/
def skew (L : Lattice d) (g : Fin d → Scalar d) (i k : Fin d) : Scalar d :=
  fun x => rayJ L k (g i) x - rayJ L i (g k) x

variable {g : Fin d → Scalar d}

theorem skew_smooth (L : Lattice d) (hs : ∀ i, ContDiff ℝ ∞ (g i)) (i k : Fin d) :
    ContDiff ℝ ∞ (skew L g i k) :=
  (rayJ_contDiff L (hs i) k).sub (rayJ_contDiff L (hs k) i)

theorem skew_per (hp : ∀ i, periodic L (g i)) (i k : Fin d) :
    periodic L (skew L g i k) := by
  intro n x
  unfold skew
  rw [rayJ_periodic (hp i) k n x, rayJ_periodic (hp k) i n x]

theorem skew_mean (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hp : ∀ i, periodic L (g i))
    (hm : ∀ i, (∫ x, g i x ∂periodMeasure L) = 0) (i k : Fin d) :
    (∫ x, skew L g i k x ∂periodMeasure L) = 0 := by
  unfold skew
  rw [integral_sub (integrable_period_continuous L (rayJ_contDiff L (hs i) k).continuous)
    (integrable_period_continuous L (rayJ_contDiff L (hs k) i).continuous),
    rayJ_mean_zero (hs i).continuous (hp i) (hm i),
    rayJ_mean_zero (hs k).continuous (hp k) (hm k), sub_zero]

theorem div_rayJ (L : Lattice d) (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (hd : ∀ x, ∑ i, partialX i (g i) x = 0) (j : Fin d) (x : X d) :
    ∑ i, partialX i (rayJ L j (g i)) x = 0 := by
  simp only [rayJ_partialX L (hs _)]
  rw [← rayJ_sum L Finset.univ
    (u := fun i => partialX i (g i)) (fun i _ => (partialX_contDiff (hs i) i).continuous)]
  simp_rw [hd]
  rw [rayJ_zero, Pi.zero_apply]

theorem div_skew (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hp : ∀ i, periodic L (g i))
    (hm : ∀ i, (∫ x, g i x ∂periodMeasure L) = 0)
    (hd : ∀ x, ∑ i, partialX i (g i) x = 0) (i : Fin d) (x : X d) :
    ∑ k, partialX k (skew L g i k) x = g i x := by
  unfold skew
  simp only [partialX_sub (rayJ_contDiff L (hs _) _) (rayJ_contDiff L (hs _) _),
    Finset.sum_sub_distrib]
  rw [rayJ_div (hs i) (hp i), hm i, div_rayJ L hs hd, sub_zero, sub_zero]

/-- First contraction of the four-index potential. -/
def first (L : Lattice d) (A : Field d) (i k j : Fin d) : Scalar d :=
  skew L (fun r => entryFn A r j) i k

/-- Double primitive with the index pairs (i,k) and (j,l). -/
def second (L : Lattice d) (A : Field d) : Four d :=
  fun i k => skew L (first L A i k)

variable (h : SmoothEquilibrium L A)
include h

theorem first_smooth (i k j : Fin d) : ContDiff ℝ ∞ (first L A i k j) :=
  skew_smooth L (fun r => h.entry_smooth r j) i k

theorem first_per (i k j : Fin d) : periodic L (first L A i k j) :=
  skew_per (fun r => h.entry_per r j) i k

theorem first_mean (i k j : Fin d) :
    (∫ x, first L A i k j x ∂periodMeasure L) = 0 :=
  skew_mean (fun r => h.entry_smooth r j) (fun r => h.entry_per r j)
    (fun r => h.entry_mean r j) i k

theorem first_contract (i j : Fin d) (x : X d) :
    ∑ k, partialX k (first L A i k j) x = entryFn A i j x := by
  apply div_skew (g := fun r => entryFn A r j)
    (fun r => h.entry_smooth r j) (fun r => h.entry_per r j)
    (fun r => h.entry_mean r j)
  intro z
  rw [← h.div z j]
  exact Finset.sum_congr rfl fun r _ => by rw [entryFn_symm A r j]

theorem first_div (i k : Fin d) (x : X d) :
    ∑ j, partialX j (first L A i k j) x = 0 := by
  unfold first skew
  simp only [partialX_sub (rayJ_contDiff L (h.entry_smooth _ _) _) (rayJ_contDiff L (h.entry_smooth _ _) _),
    Finset.sum_sub_distrib]
  rw [div_rayJ L (h.entry_smooth i) (fun z => h.div z i),
      div_rayJ L (h.entry_smooth k) (fun z => h.div z k), sub_zero]

theorem second_smooth (i k j l : Fin d) : ContDiff ℝ ∞ (second L A i k j l) :=
  skew_smooth L (first_smooth h i k) j l

theorem second_per (i k j l : Fin d) : periodic L (second L A i k j l) :=
  skew_per (first_per h i k) j l

theorem second_contract (i k j : Fin d) (x : X d) :
    ∑ l, partialX l (second L A i k j l) x = first L A i k j x :=
  div_skew (first_smooth h i k) (first_per h i k) (first_mean h i k)
    (first_div h i k) j x

theorem second_swap (i k j l : Fin d) : second L A i k j l = second L A j l i k := by
  funext x
  unfold second first skew
  simp only [rayJ_sub L (rayJ_contDiff L (h.entry_smooth _ _) _).continuous
    (rayJ_contDiff L (h.entry_smooth _ _) _).continuous]
  rw [entryFn_symm A j i, entryFn_symm A l i, entryFn_symm A j k, entryFn_symm A l k]
  rw [rayJ_comm L (h.entry_smooth i j).continuous l k,
    rayJ_comm L (h.entry_smooth k j).continuous l i,
    rayJ_comm L (h.entry_smooth i l).continuous j k,
    rayJ_comm L (h.entry_smooth k l).continuous j i]
  ring

omit h in
theorem second_skew (i k j l : Fin d) :
    second L A i k j l = fun x => -second L A i k l j x := by
  funext x
  exact (neg_sub _ _).symm

theorem second_contract_left (i j l : Fin d) (x : X d) :
    ∑ k, partialX k (second L A i k j l) x = first L A j l i x := by
  simp_rw [fun k => second_swap h i k j l]
  exact second_contract h j l i x

end StressPotential
end Milton.Elastic
