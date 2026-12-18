import Milton.Common.Isotropic
import Milton.Common.StressPrimitive

/-!
# Uniform bounds for a finite family of linear field expressions

The index may be an arbitrary set of loads. Constants are independent
of that index. We keep the measure and the squared cost explicit.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {α I : Type} [MeasurableSpace α] {μ : Measure α} {cost : I → ℝ}
  {u v : I → α → ℝ} {d : ℕ}

def L2Bound (μ : Measure α) (cost : I → ℝ) (u : I → α → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MemLp (u i) 2 μ ∧
    (∫ x, u i x ^ 2 ∂μ) ≤ C * cost i

namespace L2Bound

theorem zero (μ : Measure α) (cost : I → ℝ) :
    L2Bound μ cost (fun _ _ => 0) := by
  exact ⟨0, le_rfl, fun _ => ⟨MemLp.zero, by simp⟩⟩

theorem add (hu : L2Bound μ cost u) (hv : L2Bound μ cost v) :
    L2Bound μ cost (fun i x => u i x + v i x) := by
  obtain ⟨C,hC,hcu⟩ := hu
  obtain ⟨D,hD,hdv⟩ := hv
  refine ⟨2*C+2*D, by positivity, fun i => ?_⟩
  obtain ⟨hf,he⟩ := hcu i
  obtain ⟨hg,hg'⟩ := hdv i
  refine ⟨hf.add hg, ?_⟩
  calc
    _ ≤ ∫ x, 2 * (u i x)^2 + 2 * (v i x)^2 ∂μ := by
      apply integral_mono (hf.add hg).integrable_sq
        ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
      intro x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u i x - v i x)]
    _ ≤ _ := by
      rw [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith

theorem neg (hu : L2Bound μ cost u) : L2Bound μ cost (fun i x => -u i x) := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,fun i => ⟨(h i).1.neg, by simpa using (h i).2⟩⟩

theorem sub (hu : L2Bound μ cost u) (hv : L2Bound μ cost v) :
    L2Bound μ cost (fun i x => u i x - v i x) := by
  simp only [sub_eq_add_neg]
  exact hu.add hv.neg

theorem sum {ι : Type} (s : Finset ι) {f : ι → I → α → ℝ}
    (h : ∀ j ∈ s, L2Bound μ cost (f j)) :
    L2Bound μ cost (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero μ cost
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul_left (hu : L2Bound μ cost u) {a : α → ℝ} (ha : AEStronglyMeasurable a μ)
    {B : ℝ} (hb : ∀ᵐ x ∂μ, |a x| ≤ B) :
    L2Bound μ cost (fun i x => a x * u i x) := by
  obtain ⟨C,hC,hcu⟩ := hu
  refine ⟨B^2*C, by positivity, fun i => ?_⟩
  obtain ⟨hf,he⟩ := hcu i
  have hm : MemLp (fun x => a x * u i x) 2 μ := by
    apply (hf.const_mul B).mono (ha.mul hf.aestronglyMeasurable)
    filter_upwards [hb] with x hx
    simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _)
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∫ x, B^2 * (u i x)^2 ∂μ := by
      apply integral_mono_ae hm.integrable_sq (hf.integrable_sq.const_mul _)
      filter_upwards [hb] with x hx
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem mul_period {L : Lattice d} {u : I → X d → ℝ}
    (hu : L2Bound (periodMeasure L) cost u) {a : X d → ℝ} (ha : Continuous a) :
    L2Bound (periodMeasure L) cost (fun i x => a x * u i x) := by
  obtain ⟨C,hC⟩ := (periodBox_compact L).exists_bound_of_continuousOn ha.continuousOn
  exact hu.mul_left ha.aestronglyMeasurable
    ((ae_period_cell L).mono fun x hx => (Real.norm_eq_abs (a x)) ▸ hC x hx)

theorem ray {L : Lattice d} {u : I → X d → ℝ}
    (hu : L2Bound (periodMeasure L) cost u) (hs : ∀ i, ContDiff ℝ ∞ (u i))
    (hp : ∀ i, periodic L (u i)) (k : Fin d) :
    L2Bound (periodMeasure L) cost (fun i => rayJ L k (u i)) := by
  obtain ⟨C,hC,hcu⟩ := hu
  refine ⟨rayCost L k * C, mul_nonneg (rayCost_nonneg _ _) hC, fun i =>
    ⟨memLp_period_continuous L (rayJ_contDiff L (hs i) k).continuous, ?_⟩⟩
  rw [mul_assoc]
  exact (rayJ_l2 (hs i) (hp i) k).trans
    (mul_le_mul_of_nonneg_left (hcu i).2 (rayCost_nonneg _ _))

end L2Bound

theorem norm_sq_eq_entries (M : V d) :
    ‖M‖^2 = ∑ i, ∑ j, M.val (i,j)^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [sq]

theorem entry_abs_le (M : V d) (i j : Fin d) : |M.val (i,j)| ≤ ‖M‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le M.val (i,j)

theorem L2Bound.matrix {A : I → Field d} {ν : Measure (X d)}
    (h : ∀ i j, L2Bound ν cost (fun t => entryFn (A t) i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (∫ x, ‖A t x‖^2 ∂ν) ≤ C * cost t := by
  unfold L2Bound at h
  choose c hc he using h
  refine ⟨∑ i, ∑ j, c i j, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hc i j, fun t => ?_⟩
  have hi (i j : Fin d) : Integrable (fun x => (A t x).val (i,j)^2) ν :=
    (he i j t).1.integrable_sq
  simp only [norm_sq_eq_entries, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_le_sum fun j _ => (he i j t).2

end Milton.Elastic
