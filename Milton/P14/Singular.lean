import Milton.Targets.P14
import Milton.P14.Uniform
import Milton.P8.Isotropic
import Milton.P8.Endpoints

/-!
Isotropic response eigenvalues, at exact pure fractions and in the
interior. The rigid variable is compliance throughout.
-/
noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8 Set

variable {d : ℕ} {a b x y κ μ f : ℝ}

theorem law_iso (hd : 0 < d) (κ μ : ℝ) : law d (d * κ) (2 * μ) = iso d κ μ := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [law, mul_div_cancel_left₀ _ hd', mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem law_apply_eye (hd : 0 < d) (a b : ℝ) :
    law d a b (eye d) = a • eye d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [law_apply, trace_eye, mul_div_cancel_right₀ _ hd', ← add_smul, add_sub_cancel]

theorem law_eq_iff (hd : 2 ≤ d) :
    law d a b = law d x y ↔ a = x ∧ b = y := by
  have hd₀ : 0 < d := by omega
  obtain ⟨F, hF, hF'⟩ := exists_shear hd
  constructor
  · intro he
    constructor
    · apply smul_left_injective ℝ (eye_ne_zero hd₀)
      change a • eye d = x • eye d
      rw [← law_apply_eye hd₀ a b, he, law_apply_eye hd₀]
    · apply smul_left_injective ℝ hF'
      simpa only [law_apply, hF, mul_zero, zero_div, zero_smul, add_zero] using
        congrArg (fun A : Tensor d => A F) he
  · rintro ⟨rfl,rfl⟩
    rfl

theorem law_zero (d : ℕ) : law d 0 0 = 0 := by
  ext1 F
  simp [law_apply]

theorem law_id (d : ℕ) : law d 1 1 = ContinuousLinearMap.id ℝ (V d) := by
  ext1 F
  simp [law_apply]

theorem law_add (a b x y : ℝ) :
    law d a b + law d x y = law d (a+x) (b+y) := by
  ext1 F
  simp only [add_apply, law_apply]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  ring_nf

theorem law_smul (a b r : ℝ) : r • law d a b = law d (r*a) (r*b) := by
  ext1 F
  simp only [smul_apply, law_apply, smul_add, smul_smul]
  ring_nf

theorem law_sub (a b x y : ℝ) :
    law d a b - law d x y = law d (a-x) (b-y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (law d x y), law_smul, law_add]
  simp only [neg_one_mul, sub_eq_add_neg]

theorem law_comp (hd : 0 < d) (a b x y : ℝ) :
    (law d a b).comp (law d x y) = law d (a*x) (b*y) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  ext1 F
  rw [ContinuousLinearMap.comp_apply, law, law, law, iso_comp_apply hd]
  congr 2 <;> field_simp

theorem law_inverse (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    (law d a b).inverse = law d a⁻¹ b⁻¹ := by
  ext1 F
  obtain ⟨G, rfl⟩ := (pd_bijective (law_pd hd ha hb)).surjective F
  rw [inverse_apply (law_pd hd ha hb), law_inv_apply hd ha hb]

theorem law_psd_iff (hd : 2 ≤ d) :
    psd (law d a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [law, iso_psd_iff hd, le_div_iff₀ hd', zero_mul,
    le_div_iff₀ (by norm_num : (0:ℝ)<2), zero_mul]

theorem singularPair_iff (p : Phase) (D : Tensor d) (f x y : ℝ) :
    singularPair p D f x y ↔ law d x y ∈ exactClosure p D f := by
  constructor
  · rintro ⟨T, ht, hT⟩
    rwa [law, ← hT.eq_iso]
  · intro ht
    exact ⟨_, ht, iso_isotropic _ _ _⟩

theorem singularPair_zero (hd : 2 ≤ d) (p : Phase) {D : Tensor d} (hD : pd D)
    (x y : ℝ) : singularPair p D 0 x y ↔ x = 0 ∧ y = 0 := by
  rw [singularPair_iff, exactClosure, (endpoints_of_pd p hD).1, closure_singleton,
    mem_singleton_iff, ← law_zero d, law_eq_iff hd]

theorem singularPair_one (hd : 2 ≤ d) (p : Phase) (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) : singularPair p (law d a b) 1 x y ↔ x = a ∧ y = b := by
  have hD : pd (law d a b) := law_pd (by omega) ha hb
  rw [singularPair_iff, exactClosure, (endpoints_of_pd p hD).2.1, closure_singleton,
    mem_singleton_iff, law_eq_iff hd]

theorem phaseRoot_root (hd : 0 < d) (p : Phase) (hκ : 0 < κ) (hμ : 0 < μ) :
    root (law d (responseEigen p (d*κ)) (responseEigen p (2*μ))) (phaseRoot d p κ μ) := by
  have ha : 0 < responseEigen p (d*κ) := by cases p <;> simp only [responseEigen] <;> positivity
  have hb : 0 < responseEigen p (2*μ) := by cases p <;> simp only [responseEigen] <;> positivity
  refine ⟨law_pd hd (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb), fun F => ?_⟩
  rw [phaseRoot, ← ContinuousLinearMap.comp_apply, law_comp hd,
    Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hb.le]

/-- Solve the two signed scalar cuts after the Schur complement. -/
def scalarLimit (a m f : ℝ) : ℝ := a * (m / (m + ratio f))

theorem root_limit_eq (ha : 0 ≤ a) (m : ℝ) (hq : 0 < ratio f) (hm : 0 ≤ m) :
    Real.sqrt a * ((1 - ratio f * (m + ratio f)⁻¹) * Real.sqrt a) =
      scalarLimit a m f := by
  have h : m + ratio f ≠ 0 := (add_pos_of_nonneg_of_pos hm hq).ne'
  calc
    _ = (Real.sqrt a * Real.sqrt a) * (1 - ratio f * (m + ratio f)⁻¹) := by ring
    _ = _ := by rw [Real.mul_self_sqrt ha, scalarLimit]; field_simp; ring

theorem upper_law (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ x) (hn : 0 ≤ y) (hf : 0 < f) (hf' : f < 1) :
    upper (law d (Real.sqrt a) (Real.sqrt b)) f (law d x y) =
      law d (scalarLimit a x f) (scalarLimit b y f) := by
  have hq : 0 < ratio f := div_pos (sub_pos.mpr hf') hf
  unfold upper
  dsimp only
  rw [← law_id, law_smul, law_add, mul_one,
    law_inverse hd (add_pos_of_nonneg_of_pos hm hq) (add_pos_of_nonneg_of_pos hn hq),
    law_smul, law_sub, law_comp hd, law_comp hd,
    root_limit_eq ha _ hq hm, root_limit_eq hb _ hq hn]

theorem bulkShift_pos (hd : 2 ≤ d) (hm : 0 < μ) : 0 < bulkShift d μ := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  unfold bulkShift
  have : 0 < (d:ℝ) - 1 := sub_pos.mpr hd'
  positivity

theorem shearShift_pos (d : ℕ) (hκ : 0 < κ) (hμ : 0 < μ) : 0 < shearShift d κ μ := by
  unfold shearShift
  split <;> positivity

theorem devShare_eq (hd : d = 2 ∨ d = 3) (hκ : 0 < κ) (hμ : 0 < μ) :
    devShare d κ μ = μ / (μ + shearShift d κ μ) := by
  rcases hd with rfl|rfl <;>
    norm_num [devShare, hydroShare, bulkShift, shearShift, q] <;>
    field_simp <;> ring

theorem momentEigen_pos (p : Phase) (ha : 0 < a) (hb : 0 < b) :
    0 < momentEigen p (a / (a+b)) := by
  cases p
  · exact sub_pos.mpr ((div_lt_one (by positivity : 0 < a+b)).mpr (lt_add_of_pos_right _ hb))
  · exact div_pos ha (by positivity)

theorem uniform_psd (hd : d = 2 ∨ d = 3) (p : Phase) (hκ : 0 < κ) (hμ : 0 < μ) :
    psd (uniformMoment d p κ μ) := by
  have hd' : 2 ≤ d := by omega
  rw [uniformMoment, law_psd_iff hd', devShare_eq hd hκ hμ]
  exact ⟨(momentEigen_pos p hκ (bulkShift_pos hd' hμ)).le,
    (momentEigen_pos p hμ (shearShift_pos d hκ hμ)).le⟩

theorem void_limit {u k s : ℝ} (hu : 0 < u) (hk : 0 < k) (hs : 0 < s)
    (hf : 0 < f) (hf' : f < 1) :
    scalarLimit (responseEigen .void (u*k)) (momentEigen .void (k/(k+s))) f =
      u * f * k * s / (s+(1-f)*k) := by
  have h1 : 0 < 1-f := sub_pos.mpr hf'
  have h2 : 1 - k/(k+s) = s/(k+s) := by field_simp; ring
  rw [responseEigen, momentEigen, h2, scalarLimit, ratio]
  field_simp
  ring

theorem rigid_limit {u k s : ℝ} (hu : 0 < u) (hk : 0 < k) (hs : 0 < s)
    (hf : 0 < f) (hf' : f < 1) :
    scalarLimit (responseEigen .rigid (u*k)) (momentEigen .rigid (k/(k+s))) f =
      f / (u * (k+(1-f)*s)) := by
  have h1 : 0 < 1-f := sub_pos.mpr hf'
  rw [responseEigen, momentEigen, scalarLimit, ratio]
  field_simp
  ring

end Milton.P14
