import Milton.P7.Discrete

/-! Coordinate and diagonal second differences. A bound at one dyadic
scale implies the same bound at every coarser dyadic scale. -/

noncomputable section
namespace Milton.P7

open Filter
open scoped Topology RealInnerProductSpace

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

lemma tendsto_dyadic : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma dyadic_double (n : ℕ) : 2 * dyadic (n+1) = dyadic n := by
  unfold dyadic
  rw [pow_succ]
  ring

lemma second_double (f : Plane → ℝ) (v x : Plane) :
    second (v + v) f x =
      second v f (x+v) + second v f (x-v) + 2 * second v f x := by
  unfold second
  rw [add_assoc x v v, add_sub_cancel_right, sub_add_cancel, sub_sub]
  ring

lemma second_diagonal (f : Plane → ℝ) (u v x : Plane) :
    second (u+v) f x + second (u-v) f x =
      second u f (x+v) + second u f (x-v) + 2 * second v f x := by
  unfold second
  rw [show x+v+u = x+(u+v) by abel, show x+v-u = x-(u-v) by abel,
    show x-v+u = x+(u-v) by abel, show x-v-u = x-(u+v) by abel]
  ring

lemma second_coarser {f : Plane → ℝ} {v : Plane} {U : ℝ} {n k : ℕ} (hkn : k ≤ n)
    (h : ∀ x, second (dyadic n • v) f x ≤ U * dyadic n ^ 2) :
    ∀ x, second (dyadic k • v) f x ≤ U * dyadic k ^ 2 := by
  induction hkn with
  | refl => exact h
  | @step n hk ih =>
    apply ih
    intro x
    let d := dyadic (n+1) • v
    have he : dyadic n • v = d + d := by
      dsimp [d]
      rw [← add_smul, ← two_mul, dyadic_double]
    rw [he, second_double, ← dyadic_double n]
    dsimp [d]
    linarith only [h (x + dyadic (n+1) • v), h (x - dyadic (n+1) • v), h x]

@[simp] lemma norm_dir (i : Fin 2) : ‖dir i‖ = 1 := by
  simp [dir, EuclideanSpace.single, PiLp.norm_single]

@[simp] lemma inner_dir (x : Plane) (i : Fin 2) : ⟪x, dir i⟫ = x i := by
  simp [dir, EuclideanSpace.inner_single_right]

@[simp] lemma dir_apply (i j : Fin 2) : dir i j = if j = i then 1 else 0 := by
  simp [dir, EuclideanSpace.single, PiLp.single_apply]

lemma norm_dir_add : ‖dir 0 + dir 1‖ ^ 2 = 2 := by
  rw [norm_add_sq_real, inner_dir, dir_apply, norm_dir, norm_dir]
  norm_num

lemma norm_dir_sub : ‖dir 0 - dir 1‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, inner_dir, dir_apply, norm_dir, norm_dir]
  norm_num

lemma Semi.second_lb {f : Plane → ℝ} (hf : Semi f) (x d : Plane) (h : ℝ) :
    -(h^2 * ‖d‖^2) ≤ second (h • d) f x := by
  have hm := hf.mid x (h • d)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hm
  exact hm

lemma Semi.coord_lb {f : Plane → ℝ} (hf : Semi f) (x : Plane) (h : ℝ) (i : Fin 2) :
    -h^2 ≤ second (h • dir i) f x := by
  simpa using hf.second_lb x (dir i) h

lemma DiscreteSolution.coord_ub {ψ f : Plane → ℝ} {c h : ℝ} (hf : DiscreteSolution ψ c h f)
    (i : Fin 2) (x : Plane) : second (h • dir i) f x ≤ (c+1)*h^2 := by
  have hle := hf.upper x
  unfold lap at hle
  fin_cases i
  · change second (h • dir 0) f x ≤ _
    linarith only [hle, hf.semi.coord_lb x h 1]
  · change second (h • dir 1) f x ≤ _
    linarith only [hle, hf.semi.coord_lb x h 0]

lemma DiscreteSolution.diag_ub {ψ f : Plane → ℝ} {c h : ℝ} (hf : DiscreteSolution ψ c h f)
    (x : Plane) : second (h • (dir 0 + dir 1)) f x ≤ (4*c+6)*h^2 := by
  have d := second_diagonal f (h • dir 0) (h • dir 1) x
  rw [← smul_add, ← smul_sub] at d
  have hm := hf.semi.second_lb x (dir 0 - dir 1) h
  rw [norm_dir_sub] at hm
  linarith only [d, hm, hf.coord_ub 0 (x + h • dir 1), hf.coord_ub 0 (x - h • dir 1), hf.coord_ub 1 x]

lemma cap_expand_add (p : Plane) (r : ℝ) (x d : Plane) :
    cap p r (x+d) = cap p r x - ⟪x-p, d⟫ - ‖d‖^2 / 2 := by
  unfold cap
  rw [dist_eq_norm, show x+d-p = (x-p)+d by abel, norm_add_sq_real, dist_eq_norm]
  ring

lemma cap_expand_sub (p : Plane) (r : ℝ) (x d : Plane) :
    cap p r (x-d) = cap p r x + ⟪x-p, d⟫ - ‖d‖^2 / 2 := by
  rw [sub_eq_add_neg, cap_expand_add, inner_neg_right, norm_neg]
  ring

lemma second_cap (p : Plane) (r : ℝ) (x d : Plane) :
    second d (cap p r) x = -‖d‖^2 := by
  unfold second
  rw [cap_expand_add, cap_expand_sub]
  ring

lemma second_cap_dir (p : Plane) (r : ℝ) (x : Plane) (i : Fin 2) (h : ℝ) :
    second (h • dir i) (cap p r) x = -h^2 := by
  rw [second_cap, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]

lemma lap_cap (p : Plane) (r : ℝ) (x : Plane) (h : ℝ) :
    lap h (cap p r) x = -2 * h^2 := by
  rw [lap, second_cap_dir, second_cap_dir]
  ring

lemma cap_slope {f : Plane → ℝ} {p q x : Plane} {u v U : ℝ}
    (hp : cap p u ≤ f) (hq : cap q v ≤ f) (ep : f x = cap p u x)
    (eq : f x = cap q v x) (i : Fin 2)
    (hu : ∀ n, second (dyadic n • dir i) f x ≤ U * dyadic n ^ 2) : p i ≤ q i := by
  have h (n) : p i - q i ≤ (U+1) * dyadic n := by
    have ht := hu n
    unfold second at ht
    have h₁ := hp (x + dyadic n • dir i)
    have h₂ := hq (x - dyadic n • dir i)
    rw [cap_expand_add, ← ep, real_inner_smul_right, inner_dir, norm_smul,
      norm_dir, mul_one, Real.norm_eq_abs, sq_abs] at h₁
    rw [cap_expand_sub, ← eq, real_inner_smul_right, inner_dir, norm_smul,
      norm_dir, mul_one, Real.norm_eq_abs, sq_abs] at h₂
    apply le_of_mul_le_mul_left _ (dyadic_pos n)
    change f (x + dyadic n • dir i) + f (x - dyadic n • dir i) - 2 * f x ≤ U * dyadic n ^ 2 at ht
    simp only [PiLp.sub_apply] at h₁ h₂
    linarith only [ht, h₁, h₂]
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_dyadic.const_mul (U+1)) h
  rw [mul_zero, sub_nonpos] at hle
  exact hle

lemma cap_unique {f : Plane → ℝ} {p q x : Plane} {u v U : ℝ}
    (hp : cap p u ≤ f) (hq : cap q v ≤ f) (ep : f x = cap p u x)
    (eq : f x = cap q v x)
    (hu : ∀ i n, second (dyadic n • dir i) f x ≤ U * dyadic n ^ 2) : p = q := by
  ext i
  exact le_antisymm (cap_slope hp hq ep eq i (hu i)) (cap_slope hq hp eq ep i (hu i))

end Milton.P7
