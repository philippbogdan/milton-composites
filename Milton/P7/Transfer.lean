import Milton.P7.Contact
import Milton.P7.Projection
import Milton.P7.Extract

/-! Pass from the physical difference equations on the plane to weak
Hessians on the torus. The scaling is included here so that either obstacle
can use the same normalized curvature. -/

noncomputable section
namespace Milton.P7

open MeasureTheory Filter Set
open scoped Topology

def pullScaled (a : ℝ) (f : Plane → ℝ) (z : T) := a * f (reprPt z)

lemma pullScaled_continuous {f : Plane → ℝ} (a : ℝ) (hf : PeriodicOnPlane f) (hc : Continuous f) :
    Continuous (pullScaled a f) :=
  continuous_const.mul (hf.continuous hc)

lemma delta_pullScaled {f : Plane → ℝ} (hf : PeriodicOnPlane f)
    (a h : ℝ) (x v : Plane) :
    delta v h (pullScaled a f) (projected x) = a * (second (h • v) f x / h^2) := by
  unfold delta pullScaled second
  rw [← projected_add, ← projected_sub, hf.repr, hf.repr, hf.repr]
  ring

lemma isoDiff_pullScaled {f : Plane → ℝ} {h r : ℝ} {x : Plane}
    (hp : PeriodicOnPlane f) (hh : 0 < h) (hi : coordIso f h x r) (a : ℝ) :
    isoDiff (pullScaled a f) h (projected x) (a*r) := by
  have hne : h^2 ≠ 0 := by positivity
  constructor
  · intro i
    rw [delta_pullScaled hp, hi.1 i, mul_div_cancel_right₀ _ hne]
  · rw [delta_pullScaled hp, hi.2, mul_div_cancel_right₀ _ hne]
    ring

lemma DiscreteSolution.delta_bound {ψ f : Plane → ℝ} {c h : ℝ}
    (hf : DiscreteSolution ψ c h f) (hc : 0 ≤ c) (hh : 0 < h) (a : ℝ) (z : T) :
    (∀ i, |delta (dir i) h (pullScaled a f) z| ≤ |a| * (4*c+6)) ∧
    |delta (dir 0 + dir 1) h (pullScaled a f) z| ≤ |a| * (4*c+6) := by
  obtain ⟨x, rfl⟩ := projected_quotient.surjective z
  have hb (v) (hmin : -(4*c+6)*h^2 ≤ second (h • v) f x)
      (hmax : second (h • v) f x ≤ (4*c+6)*h^2) :
      |delta v h (pullScaled a f) (projected x)| ≤ |a| * (4*c+6) := by
    rw [delta_pullScaled hf.periodic, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    exact ⟨(le_div_iff₀ (by positivity)).mpr hmin, (div_le_iff₀ (by positivity)).mpr hmax⟩
  have hch := mul_nonneg hc (sq_nonneg h)
  constructor
  · intro i
    refine hb (dir i) ?_ ?_
    · linarith only [hch, sq_nonneg h, hf.semi.coord_lb x h i]
    · linarith only [hch, sq_nonneg h, hf.coord_ub i x]
  · apply hb _ _ (hf.diag_ub x)
    have hle' := hf.semi.second_lb x (dir 0 + dir 1) h
    rw [norm_dir_add] at hle'
    linarith only [hch, sq_nonneg h, hle']

/-- Prescribed traces and contact values give the exact weak field identities.
The zero mean of the trace recovers the physical areas. -/
theorem Obstacle.transfer {ψ : Plane → ℝ} {c : ℝ} (u : Obstacle ψ c) (hc : 0 ≤ c)
    (a : ℝ) {t d : T → ℝ} {S : Set T}
    (ht : Measurable t) (hd : Measurable d) (hs : MeasurableSet S)
    (htr : ∀ᵐ x : Plane, x ∈ tile → ∀ᶠ n in atTop,
      a * lap (u.h n) (u.f n) x = t (projected x) * (u.h n)^2)
    (hiso : ∀ᵐ x : Plane, x ∈ tile → projected x ∈ S →
      ∃ r : ℝ, a * r = d (projected x) ∧
        ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x r) :
    (∫ z : T, t z) = 0 ∧
      ∃ D : Fin 2 → W, IsHess D ∧
        (∀ᵐ z : T, trAt D z = t z) ∧ (∀ᵐ z : T, z ∈ S → isoAt D z (d z)) := by
  refine extract_hessian u.pos u.zero
    (fun n => pullScaled_continuous a (u.sol n).periodic (u.continuous_f n))
    (fun n => (u.sol n).delta_bound hc (u.pos n) a) ht hd hs ?_ ?_
  · apply projected_ae
    filter_upwards [htr] with x hx
    intro hxt
    filter_upwards [hx hxt] with n hn
    rw [delta_pullScaled (u.sol n).periodic, delta_pullScaled (u.sol n).periodic,
      ← mul_add, ← add_div, ← mul_div_assoc]
    apply (div_eq_iff (pow_ne_zero 2 (u.pos n).ne')).mpr
    exact hn
  · apply projected_ae
    filter_upwards [hiso] with x hx
    intro hxt hxs
    obtain ⟨r, hr, hr'⟩ := hx hxt hxs
    filter_upwards [hr'] with n hn
    rw [← hr]
    exact isoDiff_pullScaled (u.sol n).periodic (u.pos n) hn a

end Milton.P7
