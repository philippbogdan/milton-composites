import Milton.P6.Fields

/-!
Trial fields use the exact local constitutive relation and current
mean. Only the gradient and divergence constraints carry errors.
Keeping the trials zero off the parent makes the gluing literal addition.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Filter Set
open scoped Topology Classical InnerProductSpace

structure Trials (S A : Regions) (z : ℂ) (e j : Vec3) (X Y : ℕ → W) : Prop where
  outside : ∀ n i, ∀ᵐ x : T, x ∉ S n → X n i x = 0
  law : ∀ n i, ∀ᵐ x : T, Y n i x = (if x ∈ A n then z else 1) * X n i x
  average : ∀ n i, mean (Y n) i = (volume.real (S n) : ℂ) * j i
  grad : Tendsto (fun n => Gᗮ.starProjection (X n - block (S n) e)) atTop (𝓝 0)
  div : Tendsto (fun n => G.starProjection (Y n - block (S n) j)) atTop (𝓝 0)

namespace Trials
variable {S U A B : Regions} {z c : ℂ} {e j : Vec3}

/-- A homogeneous leaf can already be represented exactly. -/
theorem leaf (hS : ∀ n, MeasurableSet (S n))
    (hc : ∀ n x, x ∈ S n → (if x ∈ A n then z else 1) = c)
    (e : Vec3) (hj : ∀ i, j i = c * e i) :
    Trials S A z e j (fun n => block (S n) e) (fun n => block (S n) j) := by
  constructor
  · intro n i
    filter_upwards [block_apply (hS n) e i] with x h hx
    exact h.trans (ite_eq_right hx)
  · intro n i
    filter_upwards [block_apply (hS n) e i, block_apply (hS n) j i] with x he hj'
    by_cases hx : x ∈ S n
    · rw [he, hj', ite_eq_left hx, ite_eq_left hx, hc n x hx, hj]
    · rw [he, hj', ite_eq_right hx, ite_eq_right hx, mul_zero]
  · exact fun n => mean_block (hS n) j
  · simp
  · simp

variable {i : Fin 3} {θ : ℝ} {a b u v : Vec3} {X Y X' Y' : ℕ → W}

/-- Gluing requires tangential continuity of the electric jump and normal
continuity of the current jump. It preserves the pointwise law exactly. -/
theorem join (h : Split i θ S U)
    (ha : ∀ n, A n ⊆ U n) (hb : ∀ n, B n ⊆ rest S U n)
    (hL : Trials U A z a u X Y) (hR : Trials (rest S U) B z b v X' Y')
    (he : ∀ k, arith θ (a k) (b k) = e k) (ht : ∀ k, k ≠ i → a k = b k)
    (hn : u i = v i) (hj : ∀ k, arith θ (u k) (v k) = j k) :
    Trials S (fun n => A n ∪ B n) z e j (fun n => X n + X' n) (fun n => Y n + Y' n) := by
  constructor
  · intro n k
    filter_upwards [hL.outside n k, hR.outside n k, Lp.coeFn_add (X n k) (X' n k)]
      with x hl hr hx hxS
    change (X n k + X' n k) x = 0
    have hl' := hl (fun hu => hxS (h.part n hu))
    have hr' := hr (fun hu => hxS hu.1)
    rw [hx, Pi.add_apply, hl', hr', add_zero]
  · intro n k
    filter_upwards [hL.outside n k, hR.outside n k, hL.law n k, hR.law n k,
      Lp.coeFn_add (X n k) (X' n k), Lp.coeFn_add (Y n k) (Y' n k)] with x hl hr h1 h2 hx hy
    simp only [PiLp.add_apply, hx, hy, Pi.add_apply, h1, h2, mem_union]
    by_cases hu : x ∈ U n
    · have hout := hr (fun hx => hx.2 hu)
      have hnot : x ∉ B n := fun hx => (hb n hx).2 hu
      simp [hout, hnot]
    · have hout := hl hu
      have hnot : x ∉ A n := fun hx => hu (ha n hx)
      simp [hout, hnot]
  · intro n k
    rw [mean_sum, hL.average, hR.average, h.mass, h.mass_rest, ← hj k, arith]
    push_cast
    ring
  · apply h.combine _ he _ _ hL.grad hR.grad
    exact h.normal_jump _ (fun k hk => sub_eq_zero.mpr (ht k hk))
  · apply h.combine _ hj _ _ hL.div hR.div
    exact h.tangent_jump _ (sub_eq_zero.mpr hn)

end Trials
end Milton.P6
