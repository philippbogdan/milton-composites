import Milton.P9.BlockTaper
import Milton.P9.BlockCorrection

/-!
Differentiating the product along a single coordinate leaves the
tangential factors constant. Each term in the row divergence is the
difference of the two sums of ideal tile loads in that direction.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {w C : ℝ} {φ : ℝ → ℝ} {q : Fin M → ℝ → ℝ}

def envelope (M : ℕ) (φ : ℝ → ℝ) : X d → ℝ := product (fun _ => cutoff M φ)

def base (M : ℕ) (φ : ℝ → ℝ) (S : V d) : Field d := fun x => envelope M φ x • S

theorem Ramp.envelope_smooth (hr : Ramp w C φ) (M : ℕ) :
    ContDiff ℝ ∞ (envelope (d := d) M φ) :=
  product_smooth fun _ => hr.cutoff_smooth M

theorem Ramp.cutoff_deriv (hr : Ramp w C φ) (M : ℕ) (t : ℝ) :
    HasDerivAt (cutoff M φ) (normal M false φ t - normal M true φ t) t := by
  have hp := (contDiff_infty_iff_deriv.mp hr.smooth).1
  have h₁ := (hp t).hasDerivAt
  have h₂ := (hp ((M:ℝ)-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub (M:ℝ))
  unfold cutoff
  simpa only [Pi.add_apply,normal,depth,Bool.false_eq_true,ite_false,ite_true,Function.comp_def,
    mul_neg_one,sub_eq_add_neg] using! (h₁.add h₂).sub_const 1

theorem partial_line {f : X d → ℝ} (hf : ContDiff ℝ ∞ f) (x : X d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => f (x+t • Pi.single i 1)) (partialX i f x) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : X d)).const_add x
  have h := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  simpa only [partialX,zero_smul,add_zero,Function.comp_def] using h

theorem envelope_line (M : ℕ) (φ : ℝ → ℝ) (x : X d) (i : Fin d) (t : ℝ) :
    envelope M φ (x+t • Pi.single i 1) =
      cutoff M φ (x i+t) * ∏ j : Tangent i, cutoff M φ (x j) := by
  rw [envelope,product,split_product _ i]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Pi.single_eq_of_ne j.property,mul_zero,add_zero]

theorem Rows.partial (hr : Ramp w C φ) (hq : Rows w C φ q) (x : X d) (i : Fin d) :
    partialX i (envelope M φ) x = (∑ k, ideal false φ q i k x) - ∑ k, ideal true φ q i k x := by
  have hl := partial_line (hr.envelope_smooth M) x i
  simp_rw [envelope_line] at hl
  have ht := (hr.cutoff_deriv M (x i+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x i))
  simp only [add_zero,mul_one,Function.comp_def] at ht
  have he := hl.unique (ht.mul_const (∏ j : Tangent i, cutoff M φ (x j)))
  rw [he,sub_mul]
  simp only [ideal,sum_products,hq.partition]

theorem face_eq (S : V d) (P : FacePressure d M) (i : Fin d) (x : X d) :
    faceLoad S P i x = (∑ k, P i k x) • column S i := by
  rw [Finset.sum_smul]
  rfl

theorem Rows.base_div (hr : Ramp w C φ) (hq : Rows w C φ q) (S : V d) (x : X d) :
    divStress (base M φ S) x = (total S (ideal false φ q) - total S (ideal true φ q)) x := by
  ext i
  simp only [Pi.sub_apply,total,Finset.sum_apply,← Finset.sum_sub_distrib]
  unfold divStress
  apply Finset.sum_congr rfl
  intro j _
  rw [face_eq,face_eq]
  change partialX j (fun y => envelope M φ y * S.val (i,j)) x =
    (∑ k, ideal false φ q j k x) * S.val (i,j) - (∑ k, ideal true φ q j k x) * S.val (i,j)
  rw [partialX_mul (hr.envelope_smooth M) (g := fun _ => S.val (i,j)) contDiff_const,
    partialX_const,hq.partial hr]
  ring

theorem Rows.solution (hr : Ramp w C φ) (hq : Rows w C φ q) (hm : Size M w) (S : V d) :
    Solution M w ((2*C+1)^d * ‖S‖) S (total S (ideal false φ q) - total S (ideal true φ q))
      (base M φ S) := by
  refine ⟨(hr.envelope_smooth M).smul contDiff_const,?_,?_,?_,hq.base_div hr S⟩
  · apply closure_minimal _ (compact_bulk d M w).isClosed
    intro x hx j
    have hn : cutoff M φ (x j) ≠ 0 := by
      intro he
      apply hx
      rw [base,envelope,product,Finset.prod_eq_zero (Finset.mem_univ j) he,zero_smul]
    have hu := hr.cutoff_inside hm _ hn
    constructor <;> linarith [hu.1,hu.2,hm.pos]
  · intro x
    rw [base,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (product_bound (f := fun _ => cutoff M φ) (fun _ => hr.cutoff_bound M) x) (norm_nonneg _)
  · intro x hx
    have hv (j : Fin d) : cutoff M φ (x j) = 1 := by
      rw [cutoff,hr.high _ (by linarith [(hx j).1,hm.pos]),
        hr.high _ (by linarith [(hx j).2,hm.pos])]
      ring
    simp only [base,envelope,product,hv,Finset.prod_const_one,one_smul]

end Milton.P9.Central
