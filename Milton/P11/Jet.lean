import Milton.P11.HexGeometry
import Milton.P11.HexSlices
import Milton.P11.Airy

/-! Estimates on the value, first derivatives and second derivatives.
An edge band of width b can join functions differing by O(b²) and
with gradient difference O(b) at bounded cost in the Hessian. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

theorem compact_hex : IsCompact hex :=
  isCompact_Icc.of_isClosed_subset closed_hex hex_in_box

/-- A joint bound for finitely many continuous functions on a compact set. -/
theorem compact_bound {ι E : Type*} [Finite ι] [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i z, z ∈ s → |f i z| ≤ C := by
  choose M hM using fun i => hs.exists_bound_of_continuousOn (hf i).continuousOn
  obtain ⟨K,hK⟩ := (Set.finite_range M).bddAbove
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro i z hz
  rw [← Real.norm_eq_abs]
  exact ((hM i z hz).trans (hK ⟨i,rfl⟩)).trans (le_max_right _ _)

/-- First-order agreement at the appropriate scale. -/
structure CloseAt (b C : ℝ) (f g : X 2 → ℝ) (z : X 2) : Prop where
  value : |f z - g z| ≤ C*b^2
  first : ∀ i : Fin 2, |partialX i f z - partialX i g z| ≤ C*b

def BoundedAt (C : ℝ) (f : X 2 → ℝ) (z : X 2) : Prop :=
  ∀ i j : Fin 2, |partialX i (partialX j f) z| ≤ C

variable {b C K : ℝ} {f g h : X 2 → ℝ} {z : X 2}

theorem CloseAt.trans (hf : CloseAt b C f g z) (hg : CloseAt b K g h z) :
    CloseAt b (C+K) f h z := by
  constructor
  · rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hf.value hg.value)
  · intro i
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (hf.first i) (hg.first i))

theorem CloseAt.symm (hf : CloseAt b C f g z) : CloseAt b C g f z :=
  ⟨by rw [abs_sub_comm]; exact hf.value, fun i => by rw [abs_sub_comm]; exact hf.first i⟩

theorem CloseAt.refl (f : X 2 → ℝ) (z) (hb : Small b) (hC : 0 ≤ C) :
    CloseAt b C f f z := by
  constructor
  · rw [sub_self, abs_zero]
    exact mul_nonneg hC (sq_nonneg _)
  · intro i
    rw [sub_self, abs_zero]
    exact mul_nonneg hC hb.pos.le

theorem CloseAt.mono (hf : CloseAt b C f g z) (hb : Small b) (h : C ≤ K) :
    CloseAt b K f g z :=
  ⟨hf.value.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
    fun i => (hf.first i).trans (mul_le_mul_of_nonneg_right h hb.pos.le)⟩

theorem BoundedAt.mono (hf : BoundedAt C f z) (h : C ≤ K) :
    BoundedAt K f z := fun i j => (hf i j).trans h

theorem CloseAt.local {f' : X 2 → ℝ} (hf : CloseAt b C f g z)
    (h : f' =ᶠ[𝓝 z] f) : CloseAt b C f' g z := by
  constructor
  · rw [h.self_of_nhds]
    exact hf.value
  · intro i
    rw [partialX_congr h]
    exact hf.first i

theorem BoundedAt.local {f' : X 2 → ℝ} (hf : BoundedAt C f z)
    (h : f' =ᶠ[𝓝 z] f) : BoundedAt C f' z := by
  intro i j
  rw [partialX_congr (partialX_local h j)]
  exact hf i j

theorem bounded_smooth {ι : Type*} [Finite ι] (F : ι → X 2 → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i z, z ∈ hex → BoundedAt C (F i) z := by
  obtain ⟨C,hC,h⟩ := compact_bound compact_hex
    (fun (p : ι × Fin 2 × Fin 2) => partialX p.2.1 (partialX p.2.2 (F p.1)))
    (fun p => (partialX_contDiff (partialX_contDiff (hF p.1) _) _).continuous)
  exact ⟨C,hC,fun i z hz j k => h (i,j,k) z hz⟩

theorem partial_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (i : Fin 2) (x : X 2) :
    partialX i (fun y => g (f y)) x = deriv g (f x) * partialX i f x := by
  have h := ((hg.differentiable (by simp)) (f x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiable (by simp)) x).hasFDerivAt
  unfold partialX
  change fderiv ℝ (g ∘ f) x (Pi.single i 1) = _
  rw [h.fderiv]
  rfl

theorem partial_const_mul (a : ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 2) (x : X 2) :
    partialX i (fun y => a*f y) x = a * partialX i f x := by
  rw [partialX_mul contDiff_const hf, partialX_const, mul_zero, add_zero]

theorem partial_prod₂ (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (x : X 2) :
    partialX i (partialX j (fun y => f y * g y)) x =
    f x * partialX i (partialX j g) x + partialX j g x * partialX i f x +
      (g x * partialX i (partialX j f) x + partialX j f x * partialX i g x) := by
  rw [show partialX j (fun y => f y * g y) = _
      from funext (partialX_mul hf hg j)]
  rw [partialX_add (hf.mul (partialX_contDiff hg _)) (hg.mul (partialX_contDiff hf _)),
    partialX_mul hf (partialX_contDiff hg _),partialX_mul hg (partialX_contDiff hf _)]


theorem close_square {ι : Type*} [Finite ι] (f g m d : ι → X 2 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hm : ∀ i, ContDiff ℝ ∞ (m i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (he : ∀ i x, f i x - g i x = (m i x)^2 * d i x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b, Small b → ∀ i z, z ∈ hex → |m i z| ≤ 9*b →
      CloseAt b C (f i) (g i) z := by
  let k (i : ι) (j : Fin 2) (x : X 2) :=
    m i x * partialX j (d i) x + 2 * d i x * partialX j (m i) x
  have he' (i : ι) (j : Fin 2) (x : X 2) :
      partialX j (f i) x - partialX j (g i) x = m i x * k i j x := by
    have h : (fun z => f i z - g i z) = fun z => m i z * m i z * d i z :=
      funext fun z => by rw [he, sq]
    rw [← partialX_sub (hf i) (hg i), h, partialX_mul ((hm i).mul (hm i)) (hd i),
      partialX_mul (hm i) (hm i)]
    unfold k
    ring
  obtain ⟨K,hK,h₁⟩ := compact_bound compact_hex d (fun i => (hd i).continuous)
  obtain ⟨M,hM,h₂⟩ := compact_bound compact_hex (fun (p : ι × Fin 2) => k p.1 p.2)
    (fun p => by
      have h := (hm p.1).continuous
      have h' := (hd p.1).continuous
      have ha := (partialX_contDiff (hm p.1) p.2).continuous
      have hb := (partialX_contDiff (hd p.1) p.2).continuous
      unfold k
      exact (h.mul hb).add ((continuous_const.mul h').mul ha))
  refine ⟨81*K+9*M,by linarith,fun b hb i z hz hu => ?_⟩
  constructor
  · rw [he, abs_mul, abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 2) (h₁ i z hz)
      (abs_nonneg _) (sq_nonneg _)).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ M by linarith) (sq_nonneg b)]
  · intro j
    rw [he', abs_mul]
    refine (mul_le_mul hu (h₂ (i,j) z hz) (abs_nonneg _) (by linarith [hb.pos])).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) hb.pos.le]
end Milton.P11
