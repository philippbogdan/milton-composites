import Milton.P4.Cutoff
import Milton.P4.Lift

/-!
Blending the inner and outer potentials. The error costs one unit of
the scaled second derivative and three units for each mixed term.
The coefficient three converts the componentwise estimate into a
Frobenius norm bound in dimension three.
-/
noncomputable section
namespace Milton.P4.Patch
open Matrix Potential
open scoped Matrix.Norms.Frobenius

variable {A B : Milton.P4.Mat} {a b : ℝ} {f g : Vec → ℝ}

/-- Finite-dimensional real derivative coordinates in the same order
as the two Hessian indices. -/
def gradVec (f : Vec → ℝ) (x : Vec) : Vec :=
  fun i => fderiv ℝ f x (Pi.single i 1)

theorem hess_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Vec) :
    hess (f*g) x = f x • hess g x + g x • hess f x +
      vecMulVec (gradVec f x) (gradVec g x) + vecMulVec (gradVec g x) (gradVec f x) := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  ext i j
  have hfv : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x :=
    (hdf.clm_apply contDiff_const).differentiable one_ne_zero x
  have hgv : DifferentiableAt ℝ (fun y => fderiv ℝ g y (Pi.single j 1)) x :=
    (hdg.clm_apply contDiff_const).differentiable one_ne_zero x
  have h1 : DifferentiableAt ℝ (fun y => f y * fderiv ℝ g y (Pi.single j 1)) x :=
    (hd x).mul hgv
  have h2 : DifferentiableAt ℝ (fun y => g y * fderiv ℝ f y (Pi.single j 1)) x :=
    (he x).mul hfv
  simp only [hess, Matrix.of_apply, fderiv_mul (hd _) (he _), smul_apply, smul_eq_mul,
    add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, gradVec]
  rw [fderiv_fun_add h1 h2, fderiv_fun_mul (hd x) hgv, fderiv_fun_mul (he x) hfv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem gradVec_le (f : Vec → ℝ) (x : Vec) (i : Fin 3) :
    ‖gradVec f x i‖ ≤ ‖fderiv ℝ f x‖ := by
  have hs : ‖(Pi.single i 1 : Vec)‖ ≤ 1 := by simp [Pi.norm_single]
  exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)

theorem gradVec_outer (f g : Vec → ℝ) (x : Vec) :
    ‖vecMulVec (gradVec f x) (gradVec g x)‖ ≤ 3 * (‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mnorm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.vecMulVec_apply, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (gradVec_le f x i) (gradVec_le g x j) (norm_nonneg _) (norm_nonneg _)) 2
    _ = _ := by simp; ring

private theorem dot_nonneg (v : Vec) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem Lower.add (ha : Lower A a) (hb : Lower B b) : Lower (A+B) (a+b) := by
  intro v
  rw [add_mul, Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (ha v) (hb v)

theorem Lower.smul (ha : Lower A a) {t : ℝ} (ht : 0 ≤ t) : Lower (t • A) (t*a) := by
  intro v
  rw [mul_assoc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (ha v) ht

theorem Lower.mono (ha : Lower A a) (hb : b ≤ a) : Lower A b := by
  intro v
  exact (mul_le_mul_of_nonneg_right hb (dot_nonneg v)).trans (ha v)

theorem Lower.zero : Lower (0:Milton.P4.Mat) 0 := by
  intro v
  simp

theorem Lower.add_smul (ha : Lower A a) (hb : Lower B b) {t : ℝ} (ht : 0 ≤ t) :
    Lower (A + t • B) (a + t*b) :=
  ha.add (hb.smul ht)

theorem Lower.mix (ha : Lower A a) (hb : Lower B b) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Lower ((1-t) • A + t • B) ((1-t)*a + t*b) :=
  (ha.smul (sub_nonneg.mpr ht.2)).add (hb.smul ht.1)

private theorem rankOne_norm (v : Vec) : ‖vecMulVec v v‖ = v ⬝ᵥ v := by
  have eq : ‖vecMulVec v v‖ ^ 2 = (v ⬝ᵥ v) ^ 2 := by
    rw [← dot_self, dot, transpose_vecMulVec, vecMulVec_mul_vecMulVec,
      trace_vecMulVec, dotProduct_smul, smul_eq_mul, pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (dot_nonneg v)).mp eq

theorem abs_quad_le (B : Milton.P4.Mat) (v : Vec) :
    |v ⬝ᵥ (B *ᵥ v)| ≤ ‖B‖ * (v ⬝ᵥ v) := by
  have hq : dot (vecMulVec v v) B = v ⬝ᵥ (B *ᵥ v) := by
    rw [dot, transpose_vecMulVec, trace_mul_comm, Matrix.mul_vecMulVec, trace_vecMulVec,
      dotProduct_comm]
  have h := abs_dot (vecMulVec v v) B
  rwa [hq, rankOne_norm, mul_comm] at h

theorem lower_norm (B : Milton.P4.Mat) : Lower B (-‖B‖) := by
  intro v
  rw [neg_mul]
  exact (abs_le.mp (abs_quad_le B v)).1

theorem Lower.sub_norm (ha : Lower A a) (B : Milton.P4.Mat) :
    Lower B (a - ‖B-A‖) := by
  have h := ha.add (lower_norm (B-A))
  rwa [show A + (B-A) = B by abel, ← sub_eq_add_neg] at h

variable {η d : Vec → ℝ} {x : Vec} {C ε : ℝ}

/-- No division by the radius is needed, so this also includes the center. -/
theorem blend_error (hη : ContDiff ℝ 2 η) (hd : ContDiff ℝ 2 d) (hC : 0 ≤ C)
    (hη₁ : ‖x‖ * ‖fderiv ℝ η x‖ ≤ ε) (hη₂ : ‖x‖^2 * ‖hess η x‖ ≤ ε)
    (hd₀ : |d x| ≤ C * ‖x‖^6) (hd₁ : ‖fderiv ℝ d x‖ ≤ C * ‖x‖^5) :
    ‖hess (η*d) x - η x • hess d x‖ ≤ 7 * ε * C * ‖x‖^4 := by
  have h₀ : ‖d x • hess η x‖ ≤ ε * C * ‖x‖^4 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ C * ‖x‖^6 * ‖hess η x‖ := mul_le_mul_of_nonneg_right hd₀ (norm_nonneg _)
      _ = (‖x‖^2 * ‖hess η x‖) * (C * ‖x‖^4) := by ring
      _ ≤ ε * (C * ‖x‖^4) := mul_le_mul_of_nonneg_right hη₂ (by positivity)
      _ = _ := by ring
  have h₁ : ‖fderiv ℝ η x‖ * ‖fderiv ℝ d x‖ ≤ ε * C * ‖x‖^4 := by
    calc
      _ ≤ ‖fderiv ℝ η x‖ * (C * ‖x‖^5) := mul_le_mul_of_nonneg_left hd₁ (norm_nonneg _)
      _ = (‖x‖ * ‖fderiv ℝ η x‖) * (C * ‖x‖^4) := by ring
      _ ≤ ε * (C * ‖x‖^4) := mul_le_mul_of_nonneg_right hη₁ (by positivity)
      _ = _ := by ring
  have h₂ := (gradVec_outer η d x).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_comm] at h₁
  have h₃ := (gradVec_outer d η x).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
  rw [hess_mul hη hd, add_assoc, add_assoc, add_sub_cancel_left, ← add_assoc]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (ε*C*‖x‖^4 + 3*(ε*C*‖x‖^4)) + 3*(ε*C*‖x‖^4) :=
      add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₂)) h₃
    _ = _ := by ring

/-- Preserve the two lower bounds in proportion to the cutoff value, less
the explicit error in differentiating the blending factor. -/
theorem blend_lower (hf : ContDiff ℝ 2 f) (hd : ContDiff ℝ 2 d) (hη : ContDiff ℝ 2 η)
    (houter : Lower (hess f x) a) (hinner : Lower (hess (f+d) x) b)
    (hη_range : η x ∈ Set.Icc (0:ℝ) 1)
    (herror : ‖hess (η*d) x - η x • hess d x‖ ≤ ε) :
    Lower (hess (f + η*d) x) ((1-η x)*a + η x*b - ε) := by
  have h := (houter.smul (sub_nonneg.mpr hη_range.2)).add (hinner.smul hη_range.1)
  refine (h.sub_norm _).mono (sub_le_sub_left ?_ _)
  change ‖hess (fun y => f y + (η*d) y) x - ((1-η x) • hess f x +
    η x • hess (fun y => f y + d y) x)‖ ≤ ε
  have he : ContDiff ℝ 2 (η*d) := hη.mul hd
  rw [hess_add hf he, hess_add hf hd, sub_smul, one_smul, smul_add]
  rw [show hess f x + hess (η*d) x - (hess f x - η x • hess f x +
    (η x • hess f x + η x • hess d x)) = hess (η*d) x - η x • hess d x by abel]
  exact herror

open Filter Topology

/-- The added patch and its first derivatives are zero near all six faces. -/
theorem match_blend (hf : Match f) (d : Vec → ℝ) {R : ℝ} (hR : R < 1)
    (hz : ∀ x, R ≤ ‖x‖ → η x = 0) : Match (f + η*d) := by
  have he (x : Vec) (hx : 1 ≤ ‖x‖) : f + η*d =ᶠ[𝓝 x] f := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (hR.trans_le hx))] with y hy
    simp [hz y (le_of_lt hy)]
  intro x hx i hi
  have hx' : 1 ≤ ‖x‖ := by simpa [hi] using norm_le_pi_norm x i
  have hy' : 1 ≤ ‖Function.update x i 1‖ := by
    simpa using norm_le_pi_norm (Function.update x i 1) i
  rw [(he _ hx').fderiv_eq, (he _ hy').fderiv_eq]
  exact hf x hx i hi

end Milton.P4.Patch
