import Milton.Common.Certificates.Axial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section mass and first moments

Split the longitudinal coordinate, and use the product measure of
the remaining d-1 coordinates on a translated cross section.
The transverse profile is signed, normalized and centered.
-/

noncomputable section
namespace Milton.Elastic.Frame
open MeasureTheory Set
open scoped ContDiff Pointwise

variable {d : ℕ} {i : Fin d} {b : ℝ → X d} {p : Fin d → ℝ → ℝ} {q : ℝ → ℝ}

namespace Axial

abbrev Other (i : Fin d) := {j : Fin d // j ≠ i}
abbrev Section (i : Fin d) := Other i → ℝ

def insert (i : Fin d) (t : ℝ) (y : Section i) : X d :=
  fun j => if h : j = i then t else y ⟨j,h⟩

@[simp] theorem insert_i (i : Fin d) (t : ℝ) (y : Section i) : insert i t y i = t := by
  simp [insert]

def combine (i : Fin d) : (ℝ × Section i) ≃ᵐ X d where
  toFun z := insert i z.1 z.2
  invFun x := (x i, fun j => x j.val)
  left_inv z := by
    apply Prod.ext
    · exact insert_i _ _ _
    · funext j
      simp [insert, j.property]
  right_inv x := by
    funext j
    by_cases h : j = i <;> simp [insert,h]
  measurable_toFun := measurable_pi_iff.mpr fun j => by
    by_cases h : j = i
    · simpa [insert,h] using (measurable_fst : Measurable (Prod.fst : ℝ × Section i → ℝ))
    · simpa [insert,h,Function.comp_def] using (measurable_pi_apply (⟨j,h⟩ : Other i)).comp
        (measurable_snd : Measurable (Prod.snd : ℝ × Section i → Section i))
  measurable_invFun := (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun j =>
    measurable_pi_apply j.val)

theorem insert_preserving (i : Fin d) : MeasurePreserving (combine i)
    ((volume : Measure ℝ).prod (volume : Measure (Section i))) volume := by
  refine ⟨(combine i).measurable, ?_⟩
  symm
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  have he : combine i ⁻¹' (Set.univ.pi s) =
      s i ×ˢ Set.univ.pi (fun j : Other i => s j.val) := by
    ext x
    constructor
    · intro h
      refine ⟨?_, fun j _ => ?_⟩
      · simpa [combine] using h i (mem_univ _)
      · simpa [combine,insert,j.property] using h j.val (mem_univ _)
    · rintro ⟨h₁,h₂⟩ j _
      by_cases h : j = i
      · subst j
        simpa [combine] using h₁
      · simpa [combine, insert, h] using h₂ (⟨j,h⟩ : Other i) (mem_univ _)
  rw [Measure.map_apply (combine i).measurable (MeasurableSet.univ_pi hs),
    he, Measure.prod_prod, volume_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_bij (fun j _ => j.val)
  · intro j _
    exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩
  · intro j _ k _ he
    exact Subtype.ext he
  · intro j hj
    exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  · exact fun j _ => rfl

theorem split_integral (i : Fin d) {f : X d → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ t : ℝ, ∫ y : Section i, f (insert i t y) := by
  rw [← (insert_preserving i).integral_comp' f]
  exact integral_prod _ ((insert_preserving i).integrable_comp_of_integrable hf)

theorem section_support (i : Fin d) (hb : ContDiff ℝ ∞ b)
    (hc : ∀ j, HasCompactSupport (p j)) (hq : HasCompactSupport q) :
    HasCompactSupport (fun x => sectionDensity i b p x * q (x i)) := by
  let C : Fin d → Set ℝ := fun j =>
    if j = i then tsupport q else tsupport (p j) + (fun t => b t j) '' tsupport q
  have hC : IsCompact (Set.univ.pi C) := by
    apply isCompact_univ_pi
    intro j
    have h1 : IsCompact (tsupport (p j)) := hc j
    have h2 : IsCompact (tsupport q) := hq
    dsimp only [C]
    split
    · exact h2
    · exact h1.add (h2.image (contDiff_pi.mp hb j).continuous)
  refine hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hC.isClosed)
  intro x hx
  have hi : x i ∈ tsupport q := by
    apply subset_tsupport
    exact right_ne_zero_of_mul hx
  intro j _
  by_cases he : j = i
  · subst j
    simpa [C] using hi
  have hp : x j - b (x i) j ∈ tsupport (p j) := by
    apply subset_tsupport
    intro h
    apply hx
    change sectionDensity i b p x * q (x i) = 0
    rw [sectionDensity, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩) h, zero_mul]
  rw [show C j = tsupport (p j) + (fun t => b t j) '' tsupport q from ite_eq_right he]
  exact Set.mem_add.mpr ⟨_,hp,_,Set.mem_image_of_mem _ hi,sub_add_cancel _ _⟩

theorem integral_product {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) :
    (∫ x : ι → ℝ, ∏ j, f j (x j)) = ∏ j, ∫ t, f j t := by
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod f

theorem section_eq (i : Fin d) (t : ℝ) (y : Section i) :
    sectionDensity i b p (insert i t y) =
      ∏ j : Other i, p j.val (y j - b t j.val) := by
  symm
  unfold sectionDensity
  apply Finset.prod_bij (fun j _ => j.val)
  · intro j _
    exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩
  · intro j _ k _ he
    exact Subtype.ext he
  · intro j hj
    exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rw [insert_i]
    simp [insert, j.property]

theorem section_mass (i : Fin d) (b : ℝ → X d) (hm : ∀ j, (∫ x, p j x) = 1)
    (t : ℝ) : (∫ y : Section i, sectionDensity i b p (insert i t y)) = 1 := by
  simp_rw [section_eq]
  rw [integral_product (fun (j : Other i) (x : ℝ) => p j.val (x - b t j.val))]
  simp [integral_sub_right_eq_self,hm]

theorem first_translated {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hm : (∫ x, f x) = 1) (hz : (∫ x, x * f x) = 0) (a : ℝ) :
    (∫ x, x * f (x-a)) = a := by
  let g := fun x => x * f x + a * f x
  have he : (fun x => x * f (x-a)) = fun x => g (x-a) := by
    funext x
    unfold g
    ring
  have hi : Integrable (fun x => x * f x) :=
    (continuous_id.mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hk : Integrable (fun x => a * f x) :=
    (hf.integrable_of_hasCompactSupport hc).const_mul a
  rw [he, integral_sub_right_eq_self g a]
  unfold g
  rw [integral_add hi hk, hz, integral_const_mul, hm, zero_add, mul_one]

theorem section_first (i : Fin d) (b : ℝ → X d) (hi : ∀ t, b t i = t)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hc : ∀ j, HasCompactSupport (p j))
    (hm : ∀ j, (∫ x, p j x) = 1) (hz : ∀ j, (∫ x, x * p j x) = 0)
    (t : ℝ) (j : Fin d) :
    (∫ y : Section i, insert i t y j * sectionDensity i b p (insert i t y)) = b t j := by
  by_cases hji : j = i
  · subst j
    simp_rw [insert_i]
    rw [integral_const_mul, section_mass i b hm t, mul_one, hi]
  let k : Other i := ⟨j,hji⟩
  let g := fun (l : Other i) (x : ℝ) =>
    (if l = k then x else 1) * p l.val (x - b t l.val)
  have he (y : Section i) :
      insert i t y j * sectionDensity i b p (insert i t y) = ∏ l, g l (y l) := by
    rw [section_eq]
    simp only [g, Finset.prod_mul_distrib]
    congr 1
    simp [insert,hji,k]
  simp_rw [he]
  rw [integral_product g]
  have hg (l : Other i) : (∫ x, g l x) = if l = k then b t j else 1 := by
    by_cases h : l = k
    · subst l
      simp only [g, ↓reduceIte]
      exact first_translated (hp j).continuous (hc j) (hm j) (hz j) _
    · simp only [g, ite_eq_right h, one_mul]
      rw [integral_sub_right_eq_self, hm]
  simp [hg]

end Axial

theorem section_integral (hb : ContDiff ℝ ∞ b) (hi : ∀ t, b t i = t)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hc : ∀ j, HasCompactSupport (p j))
    (hm : ∀ j, (∫ x, p j x) = 1) (hz : ∀ j, (∫ x, x * p j x) = 0)
    {q : ℝ → ℝ} (hq : Continuous q) (hq' : HasCompactSupport q) :
    (∫ x, sectionDensity i b p x * q (x i)) = (∫ t, q t) ∧
      ∀ j, (∫ x, x j * (sectionDensity i b p x * q (x i))) =
        ∫ t, b t j * q t := by
  have hcont : Continuous (fun x => sectionDensity i b p x * q (x i)) :=
    (sectionDensity_smooth i hb hp).continuous.mul (hq.comp (continuous_apply i))
  have hcs := Axial.section_support i hb hc hq'
  constructor
  · rw [Axial.split_integral i (hcont.integrable_of_hasCompactSupport hcs)]
    simp_rw [Axial.insert_i, integral_mul_const, Axial.section_mass i b hm, one_mul]
  · intro j
    have hint : Integrable (fun x => x j * (sectionDensity i b p x * q (x i))) :=
      ((continuous_apply j).mul hcont).integrable_of_hasCompactSupport hcs.mul_left
    rw [Axial.split_integral i hint]
    simp_rw [Axial.insert_i, ← mul_assoc, integral_mul_const,
      Axial.section_first i b hi hp hc hm hz]

end Milton.Elastic.Frame
