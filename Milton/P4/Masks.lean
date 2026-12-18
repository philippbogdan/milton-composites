import Milton.P4.Balance
import Milton.P4.Matrix
import Milton.P6.Fields

/-!
# Columns supported in measurable regions

All additions of disjoint patches below are exact identities of L² fields.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius

variable {S T' A B : Set T} {u v w : W}

theorem inside_mono (h : A ⊆ S) (hu : u ∈ phase A) : u ∈ phase S := by
  intro i
  exact (hu i).mono fun _ hx hn => hx (fun hz => hn (h hz))

theorem inside_orthogonal (hd : Disjoint S T') (hu : u ∈ phase S) (hv : v ∈ phase T') :
    ⟪u,v⟫_ℝ = 0 := by
  rw [real_pair, PiLp.inner_apply]
  suffices h : ∑ i, ⟪u i,v i⟫_ℂ = 0 by rw [h]; rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu i, hv i] with x hx hy
  by_cases h : x ∈ S
  · simp [hy (disjoint_left.mp hd h)]
  · simp [hx h]

theorem split_norm (hd : Disjoint S T') (hu : u ∈ phase S) (hv : v ∈ phase T') :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  rw [norm_add_sq_real, inside_orthogonal hd hu hv, mul_zero, add_zero]

theorem split_pair {U V F H : Ix → W} (hd : Disjoint S T')
    (hu : ∀ i, U i ∈ phase S) (hv : ∀ i, V i ∈ phase T')
    (hf : ∀ i, F i ∈ phase S) (hh : ∀ i, H i ∈ phase T') :
    pair (fun i => U i + V i) (fun i => F i + H i) = pair U F + pair V H := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_left, inner_add_right, inner_add_right, inside_orthogonal hd (hu i) (hh i),
    inside_orthogonal hd.symm (hv i) (hf i), add_zero, zero_add]

theorem split_proj [Fact (MeasurableSet A)] [Fact (MeasurableSet B)]
    [Fact (MeasurableSet (A ∪ B))] (hd : Disjoint S T')
    (hA : A ⊆ S) (hB : B ⊆ T') (hu : u ∈ phase S) (hv : v ∈ phase T') :
    (phase (A ∪ B)).starProjection (u+v) =
      (phase A).starProjection u + (phase B).starProjection v := by
  apply PiLp.ext
  intro i
  change (phase (A ∪ B)).starProjection (u+v) i =
    (phase A).starProjection u i + (phase B).starProjection v i
  apply Lp.ext
  filter_upwards [phase_apply (A ∪ B) (u+v) i, phase_apply A u i, phase_apply B v i,
    Lp.coeFn_add ((phase A).starProjection u i) ((phase B).starProjection v i),
    Lp.coeFn_add (u i) (v i), hu i, hv i] with x h h₁ h₂ h₃ h₄ h₅ h₆
  rw [h, h₃, Pi.add_apply, h₁, h₂, mem_union]
  rw [show (u+v) i = u i + v i from rfl, h₄, Pi.add_apply]
  by_cases ha : x ∈ A
  · have hj := disjoint_left.mp hd (hA ha)
    simp [ha, show x ∉ B from fun he => hj (hB he), h₆ hj]
  by_cases hb : x ∈ B
  · simp [ha,hb, h₅ (disjoint_left.mp hd.symm (hB hb))]
  simp [ha,hb]

def col (S : Set T) (A : Mat) (i : Ix) := block S (fun j => (A j i : ℂ))

theorem col_mem (hS : MeasurableSet S) (A : Mat) (i : Ix) : col S A i ∈ phase S := by
  intro j
  exact (block_apply hS _ j).mono fun x h hx => h.trans (ite_eq_right hx)

theorem col_one (S : Set T) (i : Ix) : col S 1 i = axis i (mask S) := by
  apply PiLp.ext
  intro j
  change ((1:Mat) j i : ℂ) • mask S = _
  by_cases h : j = i <;> simp [h, Matrix.one_apply, axis_apply]

theorem axis_mask_mem (hS : MeasurableSet S) (i : Ix) : axis i (mask S) ∈ phase S := by
  rw [← col_one]
  exact col_mem hS _ _

theorem col_union (hS : MeasurableSet S) (hT : MeasurableSet T')
    (hd : Disjoint S T') (A : Mat) (i : Ix) :
    col (S ∪ T') A i = col S A i + col T' A i := by
  apply PiLp.ext
  intro j
  change (A j i : ℂ) • indicator2 (S ∪ T') =
    (A j i : ℂ) • indicator2 S + (A j i : ℂ) • indicator2 T'
  rw [indicator2_union hS hT hd, smul_add]

theorem col_sub (S : Set T) (A B : Mat) (i : Ix) :
    col S (A-B) i = col S A i - col S B i := by
  apply PiLp.ext
  intro j
  change ((A-B) j i : ℂ) • mask S = (A j i : ℂ) • mask S - (B j i : ℂ) • mask S
  rw [Matrix.sub_apply, Complex.ofReal_sub, sub_smul]

theorem col_smul (S : Set T) (a : ℝ) (A : Mat) (i : Ix) :
    col S (a • A) i = a • col S A i := by
  rw [← ofReal_smul]
  apply PiLp.ext
  intro j
  change ((a • A) j i : ℂ) • mask S = (a:ℂ) • (A j i : ℂ) • mask S
  rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]

theorem col_clip [Fact (MeasurableSet A)] (hS : MeasurableSet S)
    (ha : A ⊆ S) (M : Mat) (i : Ix) :
    (phase A).starProjection (col S M i) = col A M i := by
  apply PiLp.ext
  intro j
  apply Lp.ext
  filter_upwards [phase_apply A (col S M i) j, block_apply hS (fun k => (M k i:ℂ)) j,
    block_apply (show MeasurableSet A from Fact.out) (fun k => (M k i:ℂ)) j] with x hx hs hw
  rw [hx, col, col, hs, hw]
  by_cases h : x ∈ A
  · simp [h, ha h]
  · simp [h]

theorem col_pair (hS : MeasurableSet S) (A B : Mat) :
    pair (col S A) (col S B) = dot A B * volume.real S := by
  have hn : ‖mask S‖^2 = volume.real S := by
    rw [mask, norm_indicator2 hS, Real.sq_sqrt measureReal_nonneg]
  simp only [pair, dot, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_pair, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (⟪(A j i:ℂ) • mask S,(B j i:ℂ) • mask S⟫_ℂ).re = _
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hn]
  simp [mul_assoc]

theorem col_energy (hS : MeasurableSet S) (A : Mat) :
    energy (col S A) = ‖A‖^2 * volume.real S := by
  rw [← pair_self, col_pair hS, dot_self]

theorem col_trace (hS : MeasurableSet S) (A : Mat) :
    pair dir (col S A) = A.trace * volume.real S := by
  unfold pair
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_pair, dir, load_basis, ← mean_inner, col, mean_block hS]
  simp [mul_comm]

end Milton.P4.Spatial
