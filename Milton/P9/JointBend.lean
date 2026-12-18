import Milton.P9.JointAiry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
A single transverse component of a bar displacement. The signed distance
to each subrod axis has derivative one on its rod. This removes both
off-diagonal components of the symmetric gradient. We keep the same
estimate on every closed rod, including its two side faces.
-/
noncomputable section
namespace Milton.P9.Joint
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i k : Fin d} {a b C : ℝ} {ψ g : ℝ → ℝ}

structure Slide (a b C : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  left : ∀ x ≤ a, ψ =ᶠ[𝓝 x] fun _ => 0
  right : ∀ x ≥ b, ψ =ᶠ[𝓝 x] fun _ => 1
  bound : ∀ x ∈ Ioo a b, |deriv (deriv ψ) x| ≤ C

theorem slide_exists (hab : a < b) : ∃ C : ℝ, 0 < C ∧ ∃ ψ, Slide a b C ψ := by
  let ψ := fun t => Real.smoothTransition (3*(t-a)/(b-a)-1)
  have hs : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const)
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (smooth_deriv (smooth_deriv hs)).continuous.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),ψ,hs,?_,?_,?_⟩
  · intro t ht
    filter_upwards [gt_mem_nhds (show t < (2*a+b)/3 by linarith)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)))
  · intro t ht
    filter_upwards [lt_mem_nhds (show (a+2*b)/3 < t by linarith)] with y hy
    apply Real.smoothTransition.one_of_one_le
    have hh := (le_div_iff₀ (sub_pos.mpr hab)).mpr
      (show 2*(b-a) ≤ 3*(y-a) by linarith)
    linarith
  · intro t ht
    exact (show |deriv (deriv ψ) t| ≤ K by
      simpa [Real.norm_eq_abs] using hk t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _)

theorem Slide.outside (h : Slide a b C ψ) {t : ℝ} (ht : t ∉ Ioo a b) :
    deriv ψ t = 0 ∧ deriv (deriv ψ) t = 0 := by
  have hc : ∃ c : ℝ, ψ =ᶠ[𝓝 t] fun _ => c := by
    rcases le_or_gt t a with he|he
    · exact ⟨0,h.left t he⟩
    · exact ⟨1,h.right t (le_of_not_gt fun hb => ht ⟨he,hb⟩)⟩
  obtain ⟨c,hc⟩ := hc
  exact ⟨by simpa using hc.deriv_eq,by simpa using hc.deriv.deriv_eq⟩

def bend (i k : Fin d) (ψ g : ℝ → ℝ) (v : ℝ) (x : X d) : X d :=
  fun j => v * (axis k j * ψ (x i) - axis i j * (deriv ψ (x i) * (x k - g (x k))))

theorem bend_smooth (i k : Fin d) (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g) (v : ℝ) :
    ContDiff ℝ ∞ (bend i k ψ g v) :=
  contDiff_pi.mpr fun _ => contDiff_const.mul
    ((contDiff_const.mul (hψ.comp (coord i))).sub
    (contDiff_const.mul (((smooth_deriv hψ).comp (coord i)).mul
      ((coord k).sub (hg.comp (coord k))))))

theorem bend_ends (i k : Fin d) (h : Slide a b C ψ) (g : ℝ → ℝ) (v : ℝ) :
    (∀ x, x i ≤ a → bend i k ψ g v x = 0) ∧
    (∀ x, b ≤ x i → bend i k ψ g v x = v • axis k) := by
  constructor
  · intro x hx
    have he := h.left (x i) hx
    funext j
    simp [bend,he.self_of_nhds,he.deriv_eq]
  · intro x hx
    have he := h.right (x i) hx
    funext j
    simp [bend,he.self_of_nhds,he.deriv_eq]

theorem bend_jac (i k : Fin d) (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (v : ℝ) (x : X d) (j l : Fin d) :
    jac (bend i k ψ g v) x j l = v *
      (axis k j * (deriv ψ (x i) * axis l i) -
      axis i j * (deriv ψ (x i) * (axis l k - deriv g (x k) * axis l k) +
        (x k - g (x k)) * (deriv (deriv ψ) (x i) * axis l i))) := by
  have h₁ : ContDiff ℝ ∞ (fun z : X d => ψ (z i)) := hψ.comp (coord i)
  have h₂ : ContDiff ℝ ∞ (fun z : X d => deriv ψ (z i)) := (smooth_deriv hψ).comp (coord i)
  have h₃ : ContDiff ℝ ∞ (fun z : X d => g (z k)) := hg.comp (coord k)
  have h₄ := (coord k).sub h₃
  have h₅ := h₂.mul h₄
  have h₆ := (contDiff_const (c := axis k j)).mul h₁
  have h₇ := (contDiff_const (c := axis i j)).mul h₅
  rw [jac_entry ((bend_smooth i k hψ hg v).of_le (by simp))]
  change partialX l (fun z => v * (axis k j * ψ (z i) -
    axis i j * (deriv ψ (z i) * (z k - g (z k))))) x = _
  rw [partialX_mul contDiff_const (h₆.sub h₇),partialX_sub h₆ h₇,
    partialX_mul contDiff_const h₁,partialX_mul contDiff_const h₅,
    partialX_mul h₂ h₄,partialX_sub (coord k) h₃,
    partial_comp hψ,partial_comp (smooth_deriv hψ),partial_comp hg,coord_partial]
  simp [partialX_const]

theorem bend_strain (i k : Fin d) (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (v : ℝ) (x : X d) (h : deriv g (x k) = 0 ∨ deriv ψ (x i) = 0) :
    sym (jac (bend i k ψ g v) x) =
      (-v * deriv (deriv ψ) (x i) * (x k - g (x k))) • dyad i i := by
  have he (l m : Fin d) : axis l m = axis m l := by
    by_cases hh : m = l
    · rw [hh]
    · simp [axis,hh,Ne.symm hh]
  ext ⟨j,l⟩
  change (jac _ x j l + jac _ x l j)/2 =
    _ * ((axis i j * axis i l + axis i l * axis i j)/2)
  rw [bend_jac i k hψ hg,bend_jac i k hψ hg,he l i,he l k,he j i,he j k]
  rcases h with h|h <;> rw [h] <;> ring

theorem bend_bound (i k : Fin d) (h : Slide a b C ψ) (hc : 0 < C)
    (hg : ContDiff ℝ ∞ g) (v : X d) (x : X d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : x i ∈ Ioo a b → |x k - g (x k)| ≤ δ ∧ deriv g (x k) = 0) :
    ‖sym (jac (bend i k ψ g (v k)) x)‖ ≤ ‖v‖ * C * δ * ‖dyad i i‖ := by
  by_cases ho : x i ∈ Ioo a b
  · rw [bend_strain i k h.smooth hg _ x (Or.inl (hx ho).2), norm_smul,
      Real.norm_eq_abs,abs_mul,abs_mul,abs_neg]
    have hv : |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul hv (h.bound _ ho) (abs_nonneg _) (norm_nonneg _))
      (hx ho).1 (abs_nonneg _) (by positivity)) (norm_nonneg _)
  obtain ⟨h₁,h₂⟩ := h.outside ho
  rw [bend_strain i k h.smooth hg _ x (Or.inr h₁),h₂,mul_zero,zero_mul,zero_smul,norm_zero]
  positivity

end Milton.P9.Joint
