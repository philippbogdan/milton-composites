import Milton.P9.Sweep
import Milton.P9.CompactMoments
import Mathlib.Tactic.Linarith

/-!
# Force and couple of a swept collar

The total divergence of a compact symmetric stress has zero force
and zero couple. The two outer densities have prescribed unit mass
and first moment. Their subtraction therefore fixes the force and
the moment of the collar load even for signed densities.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
variable {d : ℕ}

theorem slab_compact (i : Fin d) (o : X d) (w B s t : ℝ) :
    IsCompact (slab i o w B s t) := by
  let u : X d := fun j => o j + if j = i then s*w else -((6*B+1)*w)
  let v : X d := fun j => o j + if j = i then t*w else (6*B+1)*w
  have he : slab i o w B s t = Icc u v := by
    ext x
    constructor
    · rintro ⟨⟨hl,hr⟩,hb⟩
      constructor
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [u,ite_eq_left]
          linarith
        · simp only [u,ite_eq_right hj]
          linarith [(abs_le.mp (hb j hj)).1]
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [v,ite_eq_left]
          linarith
        · simp only [v,ite_eq_right hj]
          linarith [(abs_le.mp (hb j hj)).2]
    · rintro ⟨hl,hr⟩
      constructor
      · have h₁ := hl i
        have h₂ := hr i
        simp only [u,v,ite_eq_left] at h₁ h₂
        constructor <;> linarith
      · intro j hj
        have h₁ := hl j
        have h₂ := hr j
        simp only [u,v,ite_eq_right hj] at h₁ h₂
        exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [he]
  exact isCompact_Icc

namespace Sweep
variable {i : Fin d} {p : ℝ → ℝ} {w r : ℝ} {hr : 0 < r} {B C ε : ℝ}
  {o m l : X d} {hm : m i = 1} {hl : l i = 1} {a b : ℝ}
  {σ : Field d} {P Q : X d → ℝ} {g : X d → X d}
  (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g)
include h

theorem stress_compact : HasCompactSupport σ :=
  (slab_compact i o w B (-6) 6).of_isClosed_subset (isClosed_tsupport _) h.stress_support

theorem lower_compact : HasCompactSupport P :=
  (slab_compact i o w B (-6) (-3)).of_isClosed_subset (isClosed_tsupport _) h.lower_support

theorem upper_compact : HasCompactSupport Q :=
  (slab_compact i o w B 3 6).of_isClosed_subset (isClosed_tsupport _) h.upper_support

theorem collar_compact : HasCompactSupport g :=
  (slab_compact i o w B (-1/8) (1/8)).of_isClosed_subset (isClosed_tsupport _) h.collar_support

theorem integrate_div {f : X d → ℝ} (hf : Continuous f) (k : Fin d) :
    (∫ x, f x * divStress σ x k) =
      (∫ x, f x * P x) * (a • m) k - (∫ x, f x * Q x) * (b • l) k +
      (∫ x, f x * g x k) := by
  have hi : Integrable (fun x => f x * P x * (a • m) k) :=
    ((hf.mul h.lower.continuous).integrable_of_hasCompactSupport h.lower_compact.mul_left).mul_const _
  have hj : Integrable (fun x => f x * Q x * (b • l) k) :=
    ((hf.mul h.upper.continuous).integrable_of_hasCompactSupport h.upper_compact.mul_left).mul_const _
  have hk : HasCompactSupport (fun x => g x k) :=
    h.collar_compact.comp_left (g := fun y : X d => y k) rfl
  have hg : Integrable (fun x => f x * g x k) :=
    (hf.mul ((continuous_apply k).comp h.collar.continuous)).integrable_of_hasCompactSupport
      hk.mul_left
  have he : (fun x => f x * divStress σ x k) = fun x =>
      f x * P x * (a • m) k - f x * Q x * (b • l) k + f x * g x k := by
    funext x
    rw [h.div,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_sub,mul_assoc]
  have hs : Integrable (fun x => f x * P x * (a • m) k - f x * Q x * (b • l) k) :=
    hi.sub hj
  rw [he,integral_add hs hg,integral_sub hi hj,integral_mul_const,integral_mul_const]

theorem balance :
    (∫ x, g x) = b • l - a • m ∧
    ∀ j k, (∫ x, x j * g x k) - (∫ x, x k * g x j) =
      o j * (b • l - a • m) k - o k * (b • l - a • m) j := by
  constructor
  · funext k
    have hi := h.integrate_div (f := fun _ => 1) continuous_const k
    simp only [one_mul,h.lower_mass,h.upper_mass,compact_div_force h.stress h.stress_compact] at hi
    have he : (∫ x, g x) k = ∫ x, g x k :=
      ((ContinuousLinearMap.proj k : X d →L[ℝ] ℝ).integral_comp_comm
        (h.collar.continuous.integrable_of_hasCompactSupport (μ := volume) h.collar_compact)).symm
    rw [he,Pi.sub_apply]
    linarith
  · intro j k
    have hc := compact_div_couple h.stress h.stress_compact j k
    rw [h.integrate_div (continuous_apply j) k,h.integrate_div (continuous_apply k) j,
      h.lower_moment,h.lower_moment,h.upper_moment,h.upper_moment] at hc
    simp only [Pi.sub_apply]
    linarith

end Sweep
end Milton.P9
