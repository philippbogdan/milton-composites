import Milton.P6.Layers
import Mathlib.Tactic.Module

/-!
Piecewise constant comparison fields on a pair of complementary layers.
For an electric-field jump only the normal component can differ.
For a current jump only the tangential components can differ.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter Set
open scoped Topology Classical InnerProductSpace

abbrev Vec3 := Fin 3 → ℂ

def vecField (e : Vec3) (w : H) : W := WithLp.toLp 2 fun i => e i • w
def block (s : Set T) (e : Vec3) : W := vecField e (mask s)

theorem block_apply {s : Set T} (hs : MeasurableSet s) (e : Vec3) (i : Fin 3) :
    ∀ᵐ x : T, block s e i x = if x ∈ s then e i else 0 := by
  change ∀ᵐ x : T, (e i • mask s) x = _
  filter_upwards [Lp.coeFn_smul (e i) (mask s), indicator2_ae hs] with x h h'
  rw [h, Pi.smul_apply, mask, h', smul_eq_mul]
  split <;> simp

theorem block_univ (e : Vec3) : block univ e = load e := by
  apply PiLp.ext
  intro i
  change e i • indicator2 (univ : Set T) = Lp.constL 2 (volume : Measure T) ℂ (e i)
  rw [indicator2_univ]
  change e i • Lp.constL 2 (volume : Measure T) ℂ 1 = _
  rw [← map_smul, smul_eq_mul, mul_one]

theorem mean_block {s : Set T} (hs : MeasurableSet s) (e : Vec3) (i : Fin 3) :
    mean (block s e) i = (volume.real s : ℂ) * e i := by
  rw [mean_inner, ← inner_conj_symm, inner_axis, inner_conj_symm]
  change ⟪mode 0, e i • mask s⟫_ℂ = _
  rw [inner_smul_right, mask_inner hs, mul_comm]

theorem mean_sum (X Y : W) (i : Fin 3) : mean (X + Y) i = mean X i + mean Y i := by
  simp only [mean_inner, inner_add_right]

private theorem vecField_normal (i : Fin 3) (v : Vec3) (hv : ∀ j, j ≠ i → v j = 0)
    (w : H) : vecField v w = v i • axis i w := by
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · simp [h, vecField]
  · simp [h, hv j h, vecField]

private theorem vecField_sum (v : Vec3) (w : H) :
    vecField v w = ∑ j, v j • axis j w := by
  rw [← sum_axis (vecField v w)]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact map_smul (axis j) (v j) w

variable {S A : Regions} {θ : ℝ} {i : Fin 3}

theorem Split.normal_jump (h : Split i θ S A) (v : Vec3) (hv : ∀ j, j ≠ i → v j = 0) :
    Tendsto (fun n => Gᗮ.starProjection (vecField v (increment θ S A n))) atTop (𝓝 0) := by
  simpa only [vecField_normal i v hv, map_smul, smul_zero] using h.normal.const_smul (v i)

theorem Split.tangent_jump (h : Split i θ S A) (v : Vec3) (hv : v i = 0) :
    Tendsto (fun n => G.starProjection (vecField v (increment θ S A n))) atTop (𝓝 0) := by
  have ht (j : Fin 3) : Tendsto (fun n => v j • G.starProjection (axis j (increment θ S A n)))
      atTop (𝓝 0) := by
    by_cases hj : j = i
    · simp [hj, hv]
    · simpa only [smul_zero] using (h.tangent j hj).const_smul (v j)
  simpa only [vecField_sum, map_sum, map_smul, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ => ht j)

/-- The jump error is exactly a scalar centered indicator times one
constant vector, independent of the local shapes of both subregions. -/
theorem Split.jump (h : Split i θ S A) {a b e : Vec3}
    (he : ∀ j, arith θ (a j) (b j) = e j) (n : ℕ) :
    block (A n) a + block (rest S A n) b - block (S n) e =
      vecField (a-b) (increment θ S A n) := by
  apply PiLp.ext
  intro j
  change a j • indicator2 (A n) + b j • indicator2 (S n \ A n) - e j • indicator2 (S n) =
    (a j - b j) • (indicator2 (A n) - (θ : ℂ) • indicator2 (S n))
  rw [← indicator2_sub (h.parent n) (h.meas n) (h.part n), ← he j, arith]
  module

/-- Add child errors and the new interface error before taking limits. -/
theorem Split.combine (h : Split i θ S A) (L : W →L[ℂ] W) {a b e : Vec3}
    (he : ∀ j, arith θ (a j) (b j) = e j) (X Y : ℕ → W)
    (hX : Tendsto (fun n => L (X n - block (A n) a)) atTop (𝓝 0))
    (hY : Tendsto (fun n => L (Y n - block (rest S A n) b)) atTop (𝓝 0))
    (hnew : Tendsto (fun n => L (vecField (a-b) (increment θ S A n))) atTop (𝓝 0)) :
    Tendsto (fun n => L ((X n + Y n) - block (S n) e)) atTop (𝓝 0) := by
  have hadd (n : ℕ) :
      L ((X n + Y n) - block (S n) e) =
        L (X n - block (A n) a) + L (Y n - block (rest S A n) b) +
        L (vecField (a-b) (increment θ S A n)) := by
    rw [← h.jump he, ← map_add, ← map_add]
    congr 1
    abel
  simpa only [hadd, add_zero] using (hX.add hY).add hnew

end Milton.P6
