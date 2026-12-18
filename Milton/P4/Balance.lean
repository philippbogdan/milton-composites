import Milton.P4.Criterion

/-!
# Coarse-field identities and signed area

We work with all three columns. Near-solenoidality and a compatible
symmetric gradient bound the mismatch between the second moment of
the selected matrix and its mean trace.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

def pair (F U : Ix → W) : ℝ := ∑ i, ⟪F i,U i⟫_ℝ

theorem pair_self (F : Ix → W) : pair F F = energy F := by
  simp only [pair, energy, real_inner_self_eq_norm_sq]

theorem dir_energy : energy dir = 3 := by
  simp [energy, dir_sq, Ix]

theorem pair_sub (F V U : Ix → W) :
    pair (fun i => F i - V i) U = pair F U - pair V U := by
  simp only [pair, inner_sub_left, Finset.sum_sub_distrib]

theorem pair_bound {F U : Ix → W} {a c : ℝ}
    (hF : ∀ i, ‖F i‖ ≤ a) (hU : ∀ i, ‖U i‖ ≤ c) :
    |pair F U| ≤ 3 * (a*c) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ha := (norm_nonneg _).trans (hF 0)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (abs_real_inner_le_norm (F i) (U i)).trans
      (mul_le_mul (hF i) (hU i) (norm_nonneg _) ha))).trans ?_
  simp [Ix]

theorem pair_proj (F U : Ix → W) :
    pair (fun i => G.starProjection (F i)) U =
      pair F (fun i => G.starProjection (U i)) := by
  simp only [pair, proj_pair]

/-- Coarse gradient compatibility is imposed at the trace, column by column. -/
def compatibleError (F : Ix → W) (p τ : H) (i : Ix) :=
  F i - dir i - G.starProjection (axis i (p + τ))

def drive (t : ℝ) (τ : H) (i : Ix) := t • G.starProjection (axis i τ)

theorem drive_mem (t : ℝ) (τ : H) (i : Ix) : drive t τ i ∈ G :=
  smul_grad (G.starProjection_apply_mem _) _

theorem drive_size {t L : ℝ} {τ : H} (ht : |t| ≤ 1) (hτ : ‖τ‖ ≤ L) (i : Ix) :
    ‖drive t τ i‖ ≤ L := by
  rw [drive, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
  exact (proj_norm G _).trans (by rw [LinearIsometry.norm_map]; exact hτ)

theorem drive_energy (t : ℝ) (τ : H) :
    energy (drive t τ) = t^2 * (‖τ‖^2 - ‖⟪mode 0,τ⟫_ℂ‖^2) := by
  simp only [energy, drive, sq_smul, ← Finset.mul_sum]
  rw [fourier_trace]

/-- p and τ are the traces of the two parts of F, with means q and r.
The scalar a is the mean signed area of U. -/
structure Compatible (b L q r a : ℝ) (p τ : H) (F U : Ix → W) : Prop where
  err : ∀ i, ‖compatibleError F p τ i‖ ≤ b^2
  sol : ∀ i, ‖G.starProjection (U i)‖ ≤ b^2
  sizeU : ∀ i, ‖U i‖ ≤ L
  sizeP : ‖p‖ ≤ L
  sizeT : ‖τ‖ ≤ L
  trF : pair dir F = q + r
  trU : pair dir U = r
  moment : pair F U = energy U
  scalar : ⟪mode 0,τ⟫_ℂ = (r:ℂ)
  area : ‖τ‖^2 = energy U + 2*a

variable {b L q r a : ℝ} {p τ : H} {F U : Ix → W}

theorem Compatible.trace_error (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hf : b ≤ 1/3) :
    |q + r - 3| ≤ b := by
  have h₁ : pair (compatibleError F p τ) dir = q + r - 3 := by
    unfold pair compatibleError
    have hn (i : Ix) : ⟪G.starProjection (axis i (p+τ)),dir i⟫_ℝ = 0 :=
      normal (G.starProjection_apply_mem _) (load_mem _)
    simp only [inner_sub_left, hn, sub_zero, real_inner_self_eq_norm_sq,
      Finset.sum_sub_distrib]
    have he : (∑ i, ⟪F i,dir i⟫_ℝ) = q + r := by
      simp_rw [real_inner_comm (dir _)]
      exact h.trF
    rw [he]
    exact congrArg _ dir_energy
  rw [← h₁]
  refine (pair_bound h.err (fun i => (dir_norm i).le)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hf hb.le]

theorem Compatible.moment_error (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hs : 16 * L * b ≤ 1) :
    |energy U - r| ≤ b := by
  have he : pair (compatibleError F p τ) U =
      energy U - r - pair (fun i => axis i (p+τ)) (fun i => G.starProjection (U i)) := by
    unfold compatibleError
    rw [pair_sub, pair_sub, h.moment, h.trU, pair_proj]
  have h₁ := pair_bound h.err h.sizeU
  rw [he] at h₁
  have h₂ := pair_bound (F := fun i => axis i (p+τ)) (a := L+L)
    (fun i => by
      rw [LinearIsometry.norm_map]
      exact (norm_add_le _ _).trans (add_le_add h.sizeP h.sizeT)) h.sol
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hs hb.le, hb]

theorem Compatible.drive_error (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hs : 16 * L * b ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    |pair (drive t τ) U| ≤ b := by
  have he : (fun i => G.starProjection (drive t τ i)) = drive t τ :=
    funext fun i => Submodule.starProjection_eq_self_iff.mpr (drive_mem _ _ i)
  have h₁ := pair_proj (drive t τ) U
  rw [he] at h₁
  rw [h₁]
  refine (pair_bound (drive_size ht h.sizeT) h.sol).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs hb.le, hb]

theorem Compatible.range (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hf : b ≤ 1/3) (hr : 2*b ≤ r) (hr' : r ≤ 1/2) :
    2 < q ∧ q < 3 := by
  have hh := abs_le.mp (h.trace_error hb hf)
  constructor <;> linarith

theorem reciprocal_range (hq : 2 < q) (hq' : q < 3) :
    1/3 < 1/q ∧ 1/q < 1/2 := by
  have hp : 0 < q := by linarith
  constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;> linarith

theorem reference_identity (t : ℝ) (D U : Ix → W) (hd : ∀ i, D i ∈ G) :
    energy (fun i => reference t i (D i) (U i)) =
      t^2 * (3 - 2 * pair dir U + energy U) + energy D - 2*t*pair D U := by
  have hi (i : Ix) : ⟪dir i,D i⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (normal (hd i) (load_mem _))
  simp only [energy, pair, reference, norm_sub_sq_real, norm_add_sq_real, sq_smul,
    real_inner_smul_right, inner_add_left, real_inner_smul_left, hi, dir_sq, mul_zero,
    add_zero, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring

theorem Compatible.reference_lower (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hf : b ≤ 1/3) (hs : 16 * L * b ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hq : t*q = 1) :
    t + energy (drive t τ) - 4*b ≤
      energy (fun i => reference t i (drive t τ i) (U i)) := by
  rw [reference_identity t _ _ (drive_mem _ _), h.trU]
  have hr := abs_le.mp (h.trace_error hb hf)
  have hm := abs_le.mp (h.moment_error hb hs)
  have h₁ : q - 2*b ≤ 3 - 2*r + energy U := by linarith
  have h₂ := (abs_le.mp (h.drive_error hb hs (by rwa [abs_of_pos ht]))).2
  have h₃ : t^2 ≤ 1 := by nlinarith only [ht, ht']
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ ht.le, mul_le_mul_of_nonneg_right ht' hb.le,
    mul_le_mul_of_nonneg_right h₃ hb.le, congrArg (t * ·) hq]

theorem floor_identity {t : ℝ} (hq : t*q = 1) :
    floorValue t = t^2 * ((3-q)-(3-q)^2) := by
  unfold floorValue
  linear_combination (t*q+1-5*t) * hq

theorem approx_square (h : |q + r - 3| ≤ b)
    (hq : 2 < q) (hq' : q < 3) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (3-q)^2 - r^2 ≤ 2*b := by
  have h₁ : (3-q) - r ≤ b := by linarith [(abs_le.mp h).1]
  have hb := (abs_nonneg _).trans h
  have h₂ := mul_le_mul h₁ (show (3-q)+r ≤ 2 by linarith) (by linarith) hb
  linarith only [h₂]

theorem Compatible.drive_upper (h : Compatible b L q r a p τ F U)
    (hb : 0 < b) (hf : b ≤ 1/3) (hs : 16 * L * b ≤ 1)
    (hr : 2*b ≤ r) (hr' : r ≤ 1/2) {x : ℝ} (hx : b ≤ x) (ha : a ≤ -64*x)
    {t : ℝ} (ht : 1/3 < t) (hq : t*q = 1) :
    energy (drive t τ) + 2*x ≤ floorValue t := by
  obtain ⟨he,he'⟩ := h.range hb hf hr hr'
  have hr₀ : 0 ≤ r := by linarith
  have hm := (abs_le.mp (h.moment_error hb hs)).2
  have hl := h.trace_error hb hf
  have hw := approx_square hl he he' hr₀ hr'
  have hu : energy U + 2*a - r^2 ≤ (3-q)-(3-q)^2 - 18*x := by
    linarith only [hw, (abs_le.mp hl).2, hm, hx, ha, hb]
  have ht' : 1/9 ≤ t^2 := by nlinarith only [ht]
  rw [drive_energy, h.area, h.scalar, Complex.norm_of_nonneg hr₀, floor_identity hq]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t),
    mul_le_mul_of_nonneg_right ht' (hb.le.trans hx)]

end Milton.P4.Spatial
