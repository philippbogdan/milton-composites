import Milton.P4.Scale
import Milton.P6.Fields

/-!
Periodic repetition with an arbitrary phase in a measurable subset of
the torus. The restriction is a contraction. On each Fourier mode it
is a modulation of the indicator, with phase of modulus one.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set UnitAddTorus
open scoped Topology Classical Milton.P6 InnerProductSpace

variable {S : Set T} (hS : MeasurableSet S)

private def scalarCopy (t : T) (n : ℕ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : T => (n+1) • x + t) (dilate_preserving t n)

private theorem scalarCopy_ae (t : T) (n : ℕ) (u : H) :
    ∀ᵐ x : T, scalarCopy t n u x = u ((n+1) • x + t) :=
  Lp.coeFn_compMeasurePreserving u (dilate_preserving t n)

def tile (t : T) (n : ℕ) : H →L[ℂ] H :=
  (weight (S.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hS)
    (by intro x; by_cases hx : x ∈ S <;> simp [hx])).comp (scalarCopy t n).toContinuousLinearMap

theorem tile_ae (t : T) (n : ℕ) (u : H) :
    ∀ᵐ x : T, tile hS t n u x = if x ∈ S then u ((n+1) • x + t) else 0 := by
  have he : ∀ᵐ x : T, tile hS t n u x =
      (if x ∈ S then (1:ℂ) else 0) * scalarCopy t n u x :=
    weight_apply (S.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hS)
      (by intro x; by_cases hx : x ∈ S <;> simp [hx]) (scalarCopy t n u)
  filter_upwards [he, scalarCopy_ae t n u] with x hx h
  rw [hx, h]
  split <;> simp

theorem tile_le (t : T) (n : ℕ) (u : H) : ‖tile hS t n u‖ ≤ ‖u‖ := by
  unfold tile
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  refine ((ContinuousLinearMap.le_of_opNorm_le _ (norm_weight_le _ _ _) _)).trans ?_
  rw [one_mul, LinearIsometry.norm_map]

private theorem fourier_copy (t : T) (n : ℕ) (k : Fin 3 → ℤ) (x : T) :
    mFourier k ((n+1) • x + t) = mFourier k t * mFourier (freq k 1 n) x := by
  change (∏ i, fourier (k i) (((n+1) • x + t) i)) =
    (∏ i, fourier (k i) (t i)) * ∏ i, fourier (freq k 1 n i) (x i)
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [freq, fourier_apply, Pi.add_apply, Pi.smul_apply, smul_add, zsmul_eq_mul,
    Int.cast_id, one_mul, mul_smul, AddCircle.toCircle_add, Circle.coe_mul]
  rw [smul_comm (k i) (n+1), ← natCast_zsmul (n := n+1), Nat.cast_add, Nat.cast_one]

theorem tile_mode (t : T) (n : ℕ) (k : Fin 3 → ℤ) :
    tile hS t n (mode k) = mFourier k t • modulate (freq k 1 n) (mask S) := by
  apply Lp.ext
  have hk : ∀ᵐ y : T, mode k y = mFourier k y := coeFn_mFourierLp 2 k
  filter_upwards [tile_ae hS t n (mode k), (dilate_preserving t n).quasiMeasurePreserving.ae hk,
    Lp.coeFn_smul (mFourier k t) (modulate (freq k 1 n) (mask S)),
    modulate_apply (freq k 1 n) (mask S), indicator2_ae hS] with x hx hm hs hq hi
  rw [hx, hm, fourier_copy, hs, Pi.smul_apply, smul_eq_mul, hq, mask, hi]
  split <;> simp

theorem tile_zero (t : T) (n : ℕ) : tile hS t n (mode 0) = mask S := by
  apply Lp.ext
  have hk : ∀ᵐ y : T, mode 0 y = 1 := by
    rw [mode_zero]
    exact Lp.coeFn_const 2 (volume : Measure T) (1:ℂ)
  filter_upwards [tile_ae hS t n (mode 0), (dilate_preserving t n).quasiMeasurePreserving.ae hk,
    indicator2_ae hS] with x hx hm hi
  rw [hx, hm, mask, hi]

/-- Localized repetition of a scalar mode satisfies every projection
test in the direction of its original frequency. -/
theorem tile_test (t : ℕ → T) (R : WaveTest) (hR : ∀ k, R k (mode k) = 0)
    (k : Fin 3 → ℤ) :
    Tendsto (fun n => R k (tile hS (t n) n (mode k))) atTop (𝓝 0) := by
  have h := modulated R hR k (show (1:ℤ) ≠ 0 by decide) (mask S)
  apply squeeze_zero_norm _ (by simpa only [norm_zero] using h.norm)
  intro n
  rw [tile_mode, map_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((ContinuousMap.norm_coe_le_norm (mFourier k) (t n)).trans_eq mFourier_norm)

/-- Restrict the fast vector field to S and extend it by zero. -/
def copies (t : T) (n : ℕ) : W →L[ℂ] W :=
  LinearMap.mkContinuous
    ({toFun := fun v => WithLp.toLp 2 fun i => tile hS t n (v i)
      map_add' := by
        intro u v
        apply PiLp.ext
        exact fun i => map_add (tile hS t n) (u i) (v i)
      map_smul' := by
        intro a u
        apply PiLp.ext
        exact fun i => map_smul (tile hS t n) a (u i)} : W →ₗ[ℂ] W) 1 (by
      intro u
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (tile_le hS t n (u i)) _)

theorem copies_ae (t : T) (n : ℕ) (v : W) (i : Fin 3) :
    ∀ᵐ x : T, copies hS t n v i x = if x ∈ S then v i ((n+1) • x + t) else 0 :=
  tile_ae hS t n (v i)

theorem copies_le (t : T) (n : ℕ) (v : W) : ‖copies hS t n v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (tile_le hS t n (v i)) _

theorem copies_load (t : T) (n : ℕ) (e : Vec3) :
    copies hS t n (load e) = block S e := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  have h : ∀ᵐ x : T, load e i x = e i := Lp.coeFn_const 2 (volume : Measure T) (e i)
  filter_upwards [copies_ae hS t n (load e) i, block_apply hS e i,
    (dilate_preserving t n).quasiMeasurePreserving.ae h] with x hx he hy
  rw [hx, he, hy]

theorem copies_vecField (t : T) (n : ℕ) (a : Vec3) (u : H) :
    copies hS t n (vecField a u) = vecField a (tile hS t n u) := by
  apply PiLp.ext
  exact fun i => map_smul (tile hS t n) (a i) u

end Milton.P4
