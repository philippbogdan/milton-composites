import Milton.Common.L2Bound

/-!
# Uniform estimates on compact joints

An index can encode the load, tilt, and number of subdivisions. Constants
are independent of this index. Only compact parameter sets and fixed
continuous coefficients enter these elementary estimates.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology

variable {α β I E : Type} [NormedAddCommGroup E] {K : Set α}
  {cost : I → ℝ} {f g : I → α → E}

def SupBound (K : Set α) (cost : I → ℝ) (f : I → α → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K → ‖f i x‖ ≤ C * cost i

namespace SupBound

theorem zero (K : Set α) (cost : I → ℝ) : SupBound K cost (fun _ _ => (0:E)) :=
  ⟨0,le_rfl,by simp⟩

theorem mono (hf : SupBound K cost f) {J : Set α} (h : J ⊆ K) :
    SupBound J cost f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i x hx => hf i x (h hx)⟩

theorem comp (hf : SupBound K cost f) {J : Set β} {p : β → α}
    (h : ∀ x ∈ J, p x ∈ K) :
    SupBound J cost (fun i x => f i (p x)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i x hx => hf i _ (h x hx)⟩

theorem add (hf : SupBound K cost f) (hg : SupBound K cost g) :
    SupBound K cost (fun i x => f i x + g i x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  exact ⟨C+D,add_nonneg hC hD, fun i x hx =>
    (norm_add_le _ _).trans ((add_le_add (hf i x hx) (hg i x hx)).trans_eq
      (add_mul _ _ _).symm)⟩

theorem sub (hf : SupBound K cost f) (hg : SupBound K cost g) :
    SupBound K cost (fun i x => f i x - g i x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  exact ⟨C+D,add_nonneg hC hD, fun i x hx =>
    (norm_sub_le _ _).trans ((add_le_add (hf i x hx) (hg i x hx)).trans_eq
      (add_mul _ _ _).symm)⟩

theorem sum {J : Type} (s : Finset J) {f : J → I → α → E}
    (h : ∀ j ∈ s, SupBound K cost (f j)) :
    SupBound K cost (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (E := E) K cost
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem smul_left [NormedSpace ℝ E] (hf : SupBound K cost f)
    {a : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x ∈ K, ‖a x‖ ≤ B) :
    SupBound K cost (fun i x => a x • f i x) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨B*C,mul_nonneg hB hC,fun i x hx => ?_⟩
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (ha x hx) (hf i x hx) (norm_nonneg _) hB

theorem smul_compact [NormedSpace ℝ E] [TopologicalSpace α] (hf : SupBound K cost f)
    (hk : IsCompact K) {a : α → ℝ} (ha : Continuous a) :
    SupBound K cost (fun i x => a x • f i x) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  exact hf.smul_left (le_max_right B 0) (fun x hx => (hB x hx).trans (le_max_left _ _))

theorem mul_compact [TopologicalSpace α] {u : I → α → ℝ} (hf : SupBound K cost u)
    (hk : IsCompact K) {a : α → ℝ} (ha : Continuous a) :
    SupBound K cost (fun i x => a x * u i x) :=
  hf.smul_compact hk ha

theorem integrate [MeasurableSpace β] [NormedSpace ℝ E] {ν : Measure β}
    [IsFiniteMeasure ν] {J : Set β} {u : I → α × β → E}
    (hu : SupBound (K ×ˢ J) cost u) (hν : ∀ᵐ y ∂ν, y ∈ J) :
    SupBound K cost (fun i x => ∫ y, u i (x,y) ∂ν) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C * ν.real univ,mul_nonneg hC measureReal_nonneg,fun i x hx => ?_⟩
  have h' : ∀ᵐ y ∂ν, ‖u i (x,y)‖ ≤ C * cost i :=
    hν.mono fun _ hy => h i _ ⟨hx,hy⟩
  apply (norm_integral_le_of_norm_le_const h').trans
  exact le_of_eq (by ring)

theorem univ_of_zero (hf : SupBound K cost f) (hc : ∀ i, 0 ≤ cost i)
    (hz : ∀ i x, x ∉ K → f i x = 0) : SupBound univ cost f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun i x _ => ?_⟩
  by_cases hx : x ∈ K
  · exact h i x hx
  · rw [hz i x hx,norm_zero]
    exact mul_nonneg hC (hc i)

theorem matrix {d : ℕ} {A : I → Field d} {K : Set (X d)}
    (hw : ∀ t, 0 ≤ cost t)
    (h : ∀ i j, SupBound K cost (fun t => entryFn (A t) i j)) : SupBound K cost A := by
  unfold SupBound at h
  choose c hc he using h
  refine ⟨∑ i, ∑ j, c i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc i j,fun t x hx => ?_⟩
  have hn : 0 ≤ (∑ i, ∑ j, c i j) * cost t :=
    mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc i j) (hw _)
  rw [← sq_le_sq₀ (norm_nonneg _) hn,norm_sq_eq_entries]
  simp only [Finset.sum_mul]
  calc
    _ ≤ ∑ i, ∑ j, (c i j * cost t)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hh := he i j t x hx
      rw [Real.norm_eq_abs] at hh
      exact sq_le_sq.mpr (hh.trans (le_abs_self _))
    _ ≤ (∑ i, ∑ j, c i j * cost t)^2 := by
      let b := fun i j => c i j * cost t
      have hp (i j : Fin d) : 0 ≤ b i j := mul_nonneg (hc _ _) (hw _)
      have hb (i j : Fin d) : b i j ≤ ∑ i, ∑ j, b i j := by
        refine (Finset.single_le_sum (f := b i) (fun j _ => hp _ j)
          (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum (f := fun i => ∑ j, b i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hp i j) (Finset.mem_univ i)
      rw [sq, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hb i j) (hp i j)

end SupBound
end Milton.Elastic
