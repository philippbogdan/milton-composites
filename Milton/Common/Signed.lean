import Milton.Common.Loads
import Milton.Common.Compact
import Milton.Common.RotateCell

/-!
The four scalar observables of a stiffness/compliance pair. Their values
on isotropic pairs are powers of the two physical eigenvalues. Their
rotation invariance holds on the full anisotropic space.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8
open scoped InnerProductSpace Matrix

variable {d : ℕ} {p : Pair d} {C S : Tensor d} {R : Mat d}

/-- Hydrostatic energy. -/
def bulkRead (σ : Sign) (p : Pair d) := quad (pick p σ) (hydro d)

/-- Average energy of an orthonormal set of trace-free loads. -/
def shearRead (B : Loads d) (σ : Sign) (p : Pair d) :=
  (∑ i, quad (pick p σ) (B.dev i)) / (q d : ℝ)

theorem reading_eq (B : Loads d) (ε η : Sign) (r : ℝ) (p : Pair d) :
    reading B ε η r p = r * bulkRead ε p + shearRead B η p := rfl

theorem continuous_bulkRead (σ : Sign) : Continuous (bulkRead (d := d) σ) :=
  (continuous_quad _).comp (continuous_pick σ)

theorem continuous_shearRead (B : Loads d) (σ : Sign) : Continuous (shearRead B σ) :=
  (continuous_finsetSum _ fun _i _ => (continuous_quad _).comp (continuous_pick σ)).div_const _

theorem isotropic_tensor {K M : ℝ} (hT : isotropic C K M) :
    C = iso d K M := by
  have hi := iso_isotropic d K M
  exact tensor_ext hT.1 hi.1 fun F => (hT.2 F).trans (hi.2 F).symm

theorem isotropic_hydro {K M : ℝ} (hT : isotropic C K M) :
    C (hydro d) = (d * K) • hydro d := by
  rw [hydro_eq_eye, map_smul, isotropic_tensor hT, iso_apply, trace_eye,
    ← add_smul]
  by_cases hd : (d : ℝ) = 0
  · have he : eye d = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), eye_inner, trace_eye]
      exact hd
    rw [he]
    simp
  have he : 2 * M + (K - 2 * M / d) * d = d * K := by field_simp; ring
  rw [he, smul_comm]

theorem isotropic_dev {K M : ℝ} (hT : isotropic C K M) (B : Loads d)
    (i : Fin (q d)) : C (B.dev i) = (2 * M) • (B.dev i) := by
  rw [isotropic_tensor hT, iso_apply, B.traceless, mul_zero, zero_smul, add_zero]

theorem quad_eigen {F : V d} {a : ℝ} (he : C F = a • F) (hu : ⟪F,F⟫_ℝ = 1) :
    quad C F = a := by
  rw [quad, he, v_inner_smul_right, hu, mul_one]

theorem eigen_pos {F : V d} {a : ℝ} (hc : pd C) (he : C F = a • F) (hu : ⟪F,F⟫_ℝ = 1) :
    0 < a := by
  rw [← quad_eigen he hu]
  exact hc.2 _ (real_inner_self_pos.mp (hu.symm ▸ zero_lt_one))

theorem inverses.eigen {F : V d} {a : ℝ} (hp : inverses C S)
    (he : C F = a • F) (ha : 0 < a) : S F = a⁻¹ • F := by
  apply pd_injective hp.1
  rw [(hp.2.2 F).2, map_smul, he, inv_smul_smul₀ ha.ne']

theorem signed_eigen {F : V d} {a : ℝ} (hp : inverses p.1 p.2)
    (he : p.1 F = a • F) (hu : ⟪F,F⟫_ℝ = 1) (σ : Sign) :
    quad (pick p σ) F = power σ a := by
  cases σ
  · exact quad_eigen he hu
  · exact quad_eigen (hp.eigen he (eigen_pos hp.1 he hu)) hu

theorem isotropic_bulkRead (hd : 0 < d) {K M : ℝ} (hp : inverses p.1 p.2)
    (hi : isotropic p.1 K M) (σ : Sign) :
    bulkRead σ p = power σ (d * K) :=
  signed_eigen hp (isotropic_hydro hi) (hydro_unit hd) σ

theorem isotropic_shearRead (hd : d = 2 ∨ d = 3) {K M : ℝ} (hp : inverses p.1 p.2)
    (hi : isotropic p.1 K M) (B : Loads d) (σ : Sign) :
    shearRead B σ p = power σ (2 * M) := by
  have hq : (q d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos hd).ne'
  unfold shearRead
  simp only [fun i => signed_eigen hp (isotropic_dev hi B i) (B.dev_unit i) σ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hq

theorem isotropic_reading (hd : d = 2 ∨ d = 3) {K M : ℝ} (hp : inverses p.1 p.2)
    (hi : isotropic p.1 K M) (B : Loads d) (ε η : Sign) (r : ℝ) :
    reading B ε η r p = r * power ε (d * K) + power η (2 * M) := by
  rw [reading_eq, isotropic_bulkRead (by omega) hp hi, isotropic_shearRead hd hp hi]

theorem isotropic_positive (hd : d = 2 ∨ d = 3) {K M : ℝ} (hp : pd C)
    (hi : isotropic C K M) : 0 < d * K ∧ 0 < 2 * M := by
  obtain ⟨B⟩ := loads_nonempty hd
  let i : Fin (q d) := ⟨0, q_pos hd⟩
  exact ⟨eigen_pos hp (isotropic_hydro hi) (hydro_unit (by omega)),
    eigen_pos hp (isotropic_dev hi B i) (B.dev_unit i)⟩

theorem Loads.dev_expand (B : Loads d) (F : V d) (ht : trace F = 0) :
    ∑ i, ⟪B.dev i, F⟫_ℝ • B.dev i = F := by
  have h := B.complete F
  rw [hydro_inner, ht, mul_zero, zero_smul, zero_add] at h
  exact h.symm

theorem Loads.pull_expand (B : Loads d) (hR : rotation R) (F : V d) (ht : trace F = 0) :
    ∑ i, ⟪pullback R (B.dev i), F⟫_ℝ • pullback R (B.dev i) = F := by
  have h := B.dev_expand (pullback Rᵀ F) (by rw [hR.transpose.trace_pullback, ht])
  have h' := congrArg (pull R hR) h
  rw [map_sum] at h'
  have hvec : pull R hR (pullback Rᵀ F) = F := by
    rw [pull_apply, ← pullback_mul, hR.1, pullback_one]
  have he i : ⟪B.dev i, pullback Rᵀ F⟫_ℝ = ⟪pullback R (B.dev i), F⟫_ℝ := by
    rw [← (pull R hR).inner_map_map, hvec, pull_apply]
  simpa only [map_smul, he, hvec, pull_apply, ← pullback_mul, hR.1, pullback_one] using h'

theorem bulkRead_turn (hR : rotation R) (σ : Sign) (p : Pair d) :
    bulkRead σ (turnPair R hR p) = bulkRead σ p := by
  rw [bulkRead, pick_turnPair, quad_turn, hR.hydro_pullback]
  rfl

theorem sum_quad_pull (hR : rotation R) (B : Loads d) (C : Tensor d) :
    ∑ i, quad C (pullback R (B.dev i)) = ∑ i, quad C (B.dev i) := by
  let E := fun i => pullback R (B.dev i)
  calc
    _ = ∑ i, ∑ j, ⟪B.dev j, E i⟫_ℝ * ⟪B.dev j, C (E i)⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := B.dev_expand (E i) (by unfold E; rw [
        hR.trace_pullback, B.traceless])
      have hi := congrArg (fun z => ⟪z, C (E i)⟫_ℝ) he
      simp only [sum_inner, v_inner_smul_left] at hi
      exact hi.symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he := B.pull_expand hR _ (B.traceless j)
      have hi := congrArg (fun z => ⟪B.dev j, C z⟫_ℝ) he
      simp only [map_sum, map_smul, inner_sum, v_inner_smul_right] at hi
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hi
      rw [real_inner_comm (E i) (B.dev j)]

theorem shearRead_turn (hR : rotation R) (B : Loads d) (σ : Sign) (p : Pair d) :
    shearRead B σ (turnPair R hR p) = shearRead B σ p := by
  simp only [shearRead, pick_turnPair, quad_turn, sum_quad_pull hR]

end Milton.Bounds
