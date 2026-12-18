import Milton.P9.BlockGeometry
import Mathlib.MeasureTheory.Integral.Pi

/-!
Product pressures with prescribed coordinate moments. The profiles
may take both signs. The product over all transverse tile indices
distributes into exactly the required sum of pressures.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {C : ℝ} {a : X d} {f : Fin d → ℝ → ℝ}

structure Profile (C a : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ t, |f t| ≤ C
  mass : (∫ t, f t) = 1
  first : (∫ t, t * f t) = a

theorem smooth_product {ι : Type} (t : Finset ι) {g : ι → X d → ℝ}
    (hg : ∀ j ∈ t, ContDiff ℝ ∞ (g j)) : ContDiff ℝ ∞ (fun x => ∏ j ∈ t, g j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert j t hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hg j (Finset.mem_insert_self _ _)).mul
      (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

def product (f : Fin d → ℝ → ℝ) (x : X d) : ℝ := ∏ j, f j (x j)

theorem product_smooth (hf : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (product f) := by
  apply smooth_product (g := fun j x => f j (x j))
  intro j _
  exact (hf j).comp (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).contDiff

theorem product_bound (hf : ∀ j t, |f j t| ≤ C) (x : X d) : |product f x| ≤ C^d := by
  rw [product,Finset.abs_prod]
  have he := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => |f j (x j)|)
    (g := fun _ => C) (fun _ _ => abs_nonneg _) (fun j _ => hf j _)
  simpa using he

theorem product_integral (f : Fin d → ℝ → ℝ) :
    (∫ x : X d, product f x) = ∏ j, ∫ t, f j t := by
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod f

theorem product_mass (h : ∀ j, Profile C (a j) (f j)) :
    (∫ x : X d, product f x) = 1 := by
  rw [product_integral]
  simp [fun j => (h j).mass]

theorem product_first (h : ∀ j, Profile C (a j) (f j)) (i : Fin d) :
    (∫ x : X d, x i * product f x) = a i := by
  let g := fun (j : Fin d) (t : ℝ) => (if j = i then t else 1) * f j t
  have he (x : X d) : x i * product f x = product g x := by
    simp only [g,product,Finset.prod_mul_distrib]
    congr 1
    simp
  have hg (j : Fin d) : (∫ t, g j t) = if j = i then a i else 1 := by
    by_cases hj : j = i
    · subst j; simpa [g] using (h i).first
    · simp [g,hj,(h j).mass]
  simp_rw [he]
  rw [product_integral]
  simp [hg]

abbrev Tangent (i : Fin d) := {j : Fin d // j ≠ i}

theorem split_product (f : Fin d → ℝ) (i : Fin d) :
    (∏ j, f j) = f i * ∏ j : Tangent i, f j := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  congr 1
  symm
  apply Finset.prod_bij (fun j _ => j.val)
  · exact fun j _ => Finset.mem_erase.mpr ⟨j.property,Finset.mem_univ _⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro j hj
    exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

def factors (p : ℝ → ℝ) (q : Fin M → ℝ → ℝ) (i : Fin d) (k : FaceTile M i) :
    Fin d → ℝ → ℝ :=
  fun j => if h : j = i then p else q (k ⟨j,h⟩)

theorem product_factors (p : ℝ → ℝ) (q : Fin M → ℝ → ℝ) (i : Fin d) (k : FaceTile M i)
    (x : X d) :
    product (factors p q i k) x = p (x i) * ∏ j : Tangent i, q (k j) (x j) := by
  rw [product,split_product _ i]
  simp only [factors,dite_eq_left]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [dite_eq_right j.property]

theorem sum_products (p : ℝ → ℝ) (q : Fin M → ℝ → ℝ) (i : Fin d) (x : X d) :
    (∑ k : FaceTile M i, product (factors p q i k) x) =
      p (x i) * ∏ j : Tangent i, ∑ l : Fin M, q l (x j) := by
  simp_rw [product_factors]
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun (j : Tangent i) (l : Fin M) => q l (x j))).symm

end Milton.P9.Central
