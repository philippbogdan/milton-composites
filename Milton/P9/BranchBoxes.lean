import Milton.P9.BranchPressure

/-!
Transmission and support at a branching section. Each transverse
coordinate belongs to one of two disjoint intervals at the child scale.
The amplitude of each pressure factor is multiplied by the same number.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {p : ℝ → ℝ}

theorem scaled_on (d : ℕ) (p : ℝ → ℝ) (s : Bool) (y : ℝ) :
    scaled d p s (offset s + radius d * y) = p y := by
  have hr := (size d).1
  rw [scaled,add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne']

theorem scaled_off (d : ℕ) (ht : tsupport p ⊆ Ioo (-1) 1) (s t : Bool)
    (hne : s ≠ t) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    scaled d p s (offset t + radius d * y) = 0 := by
  apply image_eq_zero_of_notMem_tsupport (f := p)
  intro h
  have hr := size d
  have hl := (lt_div_iff₀ hr.1).mp (ht h).1
  have hu := (div_lt_iff₀ hr.1).mp (ht h).2
  have hb := mul_le_mul_of_nonneg_left hy.2 hr.1.le
  have ha := mul_le_mul_of_nonneg_left hy.1 hr.1.le
  cases s <;> cases t <;> try contradiction
  all_goals norm_num [offset] at hl hu; linarith only [hr.2,ha,hb,hu,hl]

theorem children_on (d : ℕ) (ht : tsupport p ⊆ Ioo (-1) 1)
    (s : Bool) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    children d p (offset s + radius d * y) = (2 * radius d)⁻¹ * p y := by
  cases s
  · rw [children,scaled_on,scaled_off d ht true false (by decide) hy,add_zero]
  · rw [children,scaled_on,scaled_off d ht false true (by decide) hy,zero_add]

theorem children_ne (d : ℕ) (ht : tsupport p ⊆ Ioo (-1) 1)
    {x : ℝ} (hx : children d p x ≠ 0) :
    ∃ s : Bool, (x - offset s) / radius d ∈ Icc (-1:ℝ) 1 := by
  by_contra hn
  have he (s : Bool) : scaled d p s x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := p)
      (fun h => hn ⟨s,Ioo_subset_Icc_self (ht h)⟩)
  exact hx (by simp [children,he])

theorem center_coord (a : Child i) {k : Fin d} (hk : k ≠ i) :
    center a k = offset (a ⟨k,hk⟩) := by
  simp [center,hk,offset]

theorem put_middle (a : Child i) {x : X d} (hx : x ∈ barBox d) :
    |put a x i| ≤ radius d := by
  have hr := (size d).1
  have he : put a x i = radius d * x i := by simp [put,center]
  rw [he,abs_mul,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (abs_le.mpr ⟨hx.1 i,hx.2 i⟩)

theorem children_put (ht : tsupport p ⊆ Ioo (-1) 1) (a : Child i)
    {x : X d} (hx : x ∈ barBox d) :
    background i (children d p) (put a x) = gain d • background i p x := by
  have he (k : Fin d) (hk : k ∈ Finset.univ.erase i) :
      children d p (put a x k) = (2 * radius d)⁻¹ * p (x k) := by
    have hk' := (Finset.mem_erase.mp hk).1
    change children d p (center a k + radius d * x k) = _
    rw [center_coord a hk']
    exact children_on d ht _ ⟨hx.1 k,hx.2 k⟩
  rw [background,Finset.prod_congr rfl he,Finset.prod_mul_distrib,Finset.prod_const,
    background,smul_smul]
  simp [gain,inv_pow,mul_pow]

theorem in_child (ht : tsupport p ⊆ Ioo (-1) 1) {x : X d}
    (hm : |x i| ≤ radius d) (hx : background i (children d p) x ≠ 0) :
    ∃ a : Child i, x ∈ box a := by
  have hs (k : {j : Fin d // j ≠ i}) :
      ∃ s : Bool, (x k.val - offset s) / radius d ∈ Icc (-1:ℝ) 1 := by
    apply children_ne d ht
    intro he
    apply hx
    rw [background,Finset.prod_eq_zero (show k.val ∈ Finset.univ.erase i by simp [k.property])
      he,zero_smul]
  choose a ha using hs
  let y := fun j => (x j - center a j) / radius d
  have hr := (size d).1
  have hy (j : Fin d) : y j ∈ Icc (-1:ℝ) 1 := by
    by_cases hj : j = i
    · subst j
      change (x i - center a i) / radius d ∈ Icc (-1:ℝ) 1
      rw [show center a i = 0 by simp [center],sub_zero]
      exact ⟨(le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hm).1]),
        (div_le_iff₀ hr).mpr (by linarith [(abs_le.mp hm).2])⟩
    · unfold y
      rw [center_coord a hj]
      exact ha ⟨j,hj⟩
  refine ⟨a,y,⟨fun j => (hy j).1,fun j => (hy j).2⟩,?_⟩
  funext j
  change center a j + radius d * ((x j - center a j)/radius d) = x j
  field_simp
  ring

end Milton.P9.Branch.Cell
