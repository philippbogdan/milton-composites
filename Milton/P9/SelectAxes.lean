import Milton.P9.AffineAlgebra

/-! Common physical coordinates for finitely many nonzero stresses.

First choose one vector on which all the quadratic forms are nonzero.
One may perturb the previous vector by ±t v. The parallelogram identity
ensures that at least one sign works, and small t preserves the earlier
inequalities. Then use that common vector for each row of a matrix and
add a small multiple of the identity. All diagonal entries and column
sums remain nonzero by continuity. The inverse is explicit. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds Filter Topology
open scoped Matrix

variable {d : ℕ} {ι : Type}
namespace Axes

def form (H : V d) (x : X d) : ℝ := x ⬝ᵥ (mat H *ᵥ x)

theorem form_continuous (H : V d) : Continuous (form H) :=
  continuous_id.dotProduct ((continuous_const (y := mat H)).matrix_mulVec continuous_id)

theorem form_add (H : V d) (x y : X d) :
    form H (x+y) = form H x + form H y +
      (x ⬝ᵥ (mat H *ᵥ y) + y ⬝ᵥ (mat H *ᵥ x)) := by
  simp only [form,Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  ring

theorem form_parallelogram (H : V d) (x y : X d) (t : ℝ) :
    form H (x+t • y) + form H (x-t • y) = 2*form H x + 2*t^2*form H y := by
  rw [sub_eq_add_neg,← neg_smul,form_add,form_add]
  simp only [form,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem form_nonzero {H : V d} (h : H ≠ 0) : ∃ x, form H x ≠ 0 := by
  by_contra! hz
  apply h
  apply mat_injective
  ext i j
  have he := form_add H (Pi.single i 1) (Pi.single j 1)
  simp only [hz,Matrix.mulVec_single_one,single_dotProduct,Matrix.col_apply,one_mul] at he
  rw [mat_symm H j i] at he
  rw [mat_zero,Matrix.zero_apply]
  linarith only [he]

theorem simultaneous (H : ι → V d) (h : ∀ i, H i ≠ 0) (s : Finset ι) :
    ∃ x : X d, ∀ i ∈ s, form (H i) x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases he : form (H i) x ≠ 0
    · exact ⟨x,by simpa only [Finset.forall_mem_insert] using And.intro he hx⟩
    obtain ⟨y,hy⟩ := form_nonzero (h i)
    have hs : ∀ᶠ u in 𝓝 x, ∀ j ∈ s, form (H j) u ≠ 0 :=
      (eventually_all_finite s.finite_toSet).mpr
        fun j hj => (form_continuous _).continuousAt.eventually_ne (hx j hj)
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (hid.smul (tendsto_const_nhds (x := y)))
    have hm : Tendsto (fun t : ℝ => x - t • y) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub (hid.smul (tendsto_const_nhds (x := y)))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',hp',hm'⟩ := (ht.and ((hp.eventually hs).and (hm.eventually hs))).exists
    have hor : form (H i) (x+t • y) ≠ 0 ∨ form (H i) (x-t • y) ≠ 0 := by
      by_contra! hzero
      have hh := form_parallelogram (H i) x y t
      rw [hzero.1,hzero.2,not_ne_iff.mp he,mul_zero,zero_add,zero_add] at hh
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ ht'.ne')) hy hh.symm
    rcases hor with hpos | hneg
    · exact ⟨x+t • y,by simpa only [Finset.forall_mem_insert] using And.intro hpos hp'⟩
    · exact ⟨x-t • y,by simpa only [Finset.forall_mem_insert] using And.intro hneg hm'⟩

def common (x : X d) : Mat d := Matrix.of fun _ j => x j

def basis (x : X d) (t : ℝ) : Mat d := t • (1 : Mat d) + common x

theorem common_square (x : X d) : common x * common x = (∑ j, x j) • common x := by
  ext i j
  simp only [common,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]

theorem inverse_basis (x : X d) {t : ℝ} (ht : 0 < t) (hs : t + ∑ k, x k ≠ 0) :
    ∃ A : Mat d, A * basis x t = 1 := by
  let s := ∑ k, x k
  have he : ((t+s) • (1 : Mat d) - common x) * basis x t = ((t+s)*t) • (1 : Mat d) := by
    unfold basis
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_one, common_square, smul_add,smul_smul,add_smul t s,add_sub_cancel_right]
  refine ⟨((t+s)*t)⁻¹ • ((t+s) • (1 : Mat d) - common x),?_⟩
  rw [Matrix.smul_mul,he,inv_smul_smul₀ (mul_ne_zero hs ht.ne')]

theorem basis_continuous (x : X d) (i : Fin d) : Continuous (fun t => basis x t i) := by
  apply continuous_pi
  intro j
  change Continuous (fun t : ℝ => t * (1 : Mat d) i j + x j)
  exact (continuous_id.mul continuous_const).add continuous_const

theorem basis_entry (x : X d) (H : V d) (i j : Fin d) (t : ℝ) :
    (pullback (basis x t)ᵀ H).val (i,j) =
      basis x t i ⬝ᵥ (mat H *ᵥ basis x t j) := by
  change mat (pullback (basis x t)ᵀ H) i j = _
  rw [mat_pullback,Matrix.transpose_transpose,Matrix.mul_assoc]
  rfl

theorem select_near (x : X d) (H : V d) (hd : 0 < d) (hx : form H x ≠ 0) (j : Fin d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (pullback (basis x t)ᵀ H).val (j,j) ≠ 0 ∧
      (∑ k, (pullback (basis x t)ᵀ H).val (k,j)) ≠ 0 := by
  have hcont (i : Fin d) : Continuous (fun t => (pullback (basis x t)ᵀ H).val (i,j)) := by
    simp only [basis_entry]
    exact (basis_continuous x i).dotProduct
      ((continuous_const (y := mat H)).matrix_mulVec (basis_continuous x j))
  have hbase (i : Fin d) : (pullback (basis x 0)ᵀ H).val (i,j) = form H x := by
    rw [basis_entry,basis,zero_smul,zero_add]
    rfl
  have hsum := continuous_finsetSum Finset.univ (fun i _ => hcont i)
  refine ((ContinuousAt.eventually_ne (hcont j).continuousAt ?_).and
    (ContinuousAt.eventually_ne hsum.continuousAt ?_)).filter_mono nhdsWithin_le_nhds
  · rwa [hbase]
  · simp only [hbase, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hd.ne') hx

end Axes

theorem selectAxes (hd : 2 ≤ d) [Fintype ι] (H : ι → V d) (h : ∀ i, H i ≠ 0) :
    ∃ A B : Mat d, A*B = 1 ∧ ∀ i j, (pullback Bᵀ (H i)).val (j,j) ≠ 0 ∧
      (∑ k, (pullback Bᵀ (H i)).val (k,j)) ≠ 0 := by
  obtain ⟨x,hx⟩ := Axes.simultaneous H h Finset.univ
  have hgood := eventually_all.mpr (fun i => eventually_all.mpr
    (Axes.select_near x (H i) (by omega) (hx i (Finset.mem_univ _))))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t + ∑ k, x k ≠ 0 := by
    by_cases hz : ∑ k, x k = 0
    · filter_upwards [ht] with t ht'
      simpa [hz] using ht'.ne'
    · exact (show Continuous (fun t : ℝ => t + ∑ k, x k) from
        continuous_id.add continuous_const).continuousAt.eventually_ne
        (by simpa using hz) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht',hs',hg⟩ := (ht.and (hs.and hgood)).exists
  obtain ⟨A,ha⟩ := Axes.inverse_basis x ht' hs'
  exact ⟨A,_,ha,hg⟩

end Milton.P9
