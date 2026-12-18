import Milton.Common.TorusKernel
import Milton.Common.ModeGradient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
Convolution against the positive kernels conserves the integral and
converges strongly in real L² on the unit torus. Approximation by finite
Fourier sums gives continuous comparison functions. Compactness makes
their oscillation small wherever the kernel is nonzero.
-/

noncomputable section
namespace Milton.Elastic.Mollify
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
attribute [local instance] instMeasureSpaceUnitAddCircle

variable {d : ℕ}

def smoothen (n : ℕ) (f : Torus d → ℝ) (x : Torus d) :=
  ∫ y, kernel n (x-y) * f y

theorem int_kernel_prod (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f) :
    Integrable (fun p : Torus d × Torus d => kernel n (p.1-p.2) * f p.2)
      (volume.prod volume) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (kernel_continuous (d := d) n).continuousOn
  exact (hf.comp_snd volume).bdd_mul
    (((kernel_continuous n).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
    (c := C) (Eventually.of_forall fun _ => hC _ (mem_univ _))

theorem int_kernel_left (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f) (x : Torus d) :
    Integrable (fun y => kernel n (x-y) * f y) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (kernel_continuous (d := d) n).continuousOn
  exact hf.bdd_mul
    (((kernel_continuous n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (c := C) (Eventually.of_forall fun _ => hC _ (mem_univ _))

theorem smoothen_integrable (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f) :
    Integrable (smoothen n f) := (int_kernel_prod n hf).integral_prod_left

theorem smoothen_mean (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f) :
    (∫ x, smoothen n f x) = ∫ x, f x := by
  unfold smoothen
  rw [integral_integral_swap (f := fun x y => kernel n (x-y) * f y) (int_kernel_prod n hf)]
  simp only [integral_mul_const, integral_sub_right_eq_self, kernel_unit, one_mul]

/-- Continuous real functions are L² dense, by the full Fourier expansion. -/
theorem torus_dense {f : Torus d → ℝ} (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(Torus d, ℝ), (∫ x, (f x - g x)^2) ≤ δ^2 := by
  let F := hf.toLp f
  let J := (ContinuousMap.toLp 2 volume ℝ : C(Torus d, ℝ) →L[ℝ] Transport.H d)
  have hr (k : Fin d → ℤ) (b : Bool) :
      Transport.mode k b ∈ LinearMap.range J.toLinearMap := by
    unfold Transport.mode
    exact ⟨_,rfl⟩
  have hterm (k : Fin d → ℤ) : Transport.realTerm F k ∈ LinearMap.range J.toLinearMap :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hr k false)) (Submodule.smul_mem _ _ (hr k true))
  have hlim : Tendsto (fun s : Finset (Fin d → ℤ) => ∑ k ∈ s, Transport.realTerm F k)
      atTop (𝓝 F) := Transport.hasSum_realTerm _
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp hlim δ hδ).exists
  obtain ⟨g,hg⟩ := (LinearMap.mem_range.mp
    ((LinearMap.range J.toLinearMap).sum_mem (t := s) fun k _ => hterm k))
  change J g = _ at hg
  rw [← hg, dist_comm, dist_eq_norm] at hs
  refine ⟨g, ?_⟩
  have he : (∫ x, (f x - g x)^2) = ‖F - J g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub F (J g), hf.coeFn_toLp,
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) volume g] with x h₁ h₂ h₃
    rw [Real.inner_apply, h₁, Pi.sub_apply]
    simp only [F,J,h₂,h₃,sq]
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) hs.le _

/-- Uniform small oscillation on the support, by separation of the
diagonal from a compact set of pairs with a fixed positive oscillation. -/
theorem uniform_kernel (g : C(Torus d, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Torus d, kernel n (x-y) ≠ 0 →
      |g y - g x| ≤ δ := by
  let K : Set (Torus d × Torus d) := {z | δ ≤ |g z.2 - g z.1|}
  have hK : IsCompact K := (isClosed_le continuous_const
    ((g.continuous.comp continuous_snd).sub (g.continuous.comp continuous_fst)).abs).isCompact
  let B := (fun z : Torus d × Torus d => z.1 - z.2) '' K
  have hB : IsCompact B := hK.image (continuous_fst.sub continuous_snd)
  have hz : 0 ∉ B := by
    rintro ⟨⟨x,y⟩,hxy,he⟩
    change δ ≤ |g y - g x| at hxy
    have : x = y := sub_eq_zero.mp he
    rw [this, sub_self, abs_zero] at hxy
    exact hδ.not_ge hxy
  filter_upwards [kernel_vanish hB hz] with n hn x y hxy
  exact le_of_not_gt fun h => hxy (hn _ ⟨(x,y),h.le,rfl⟩)

theorem tangent_estimate (u a b c d δ : ℝ) (h : |c - d| ≤ δ) :
    2*u*a - (2*u*b + u^2) ≤ 3 * ((a-c)^2 + (δ^2 + (b-d)^2)) := by
  have hh := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith only [hh,sq_nonneg (u - (a-b)), sq_nonneg ((a-c)-(c-d)),
    sq_nonneg ((c-d)-(d-b)), sq_nonneg ((d-b)-(a-c))]

theorem smoothen_error (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f)
    (g : Torus d → ℝ) (hi : Integrable (fun x => (f x - g x)^2)) {δ : ℝ}
    (h : ∀ x y, kernel n (x-y) ≠ 0 → |g y - g x| ≤ δ) (x : Torus d) :
    (smoothen n f x - f x)^2 ≤
      3 * (smoothen n (fun y => (f y - g y)^2) x + (δ^2 + (f x-g x)^2)) := by
  let u := smoothen n f x - f x
  let D := 2*u*f x + u^2
  let B := δ^2 + (f x-g x)^2
  have hk : Integrable (fun y => kernel n (x-y)) :=
    ((kernel_continuous n).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : (∫ y, 2*u * (kernel n (x-y) * f y) - D * kernel n (x-y)) ≤
      ∫ y, 3 * (kernel n (x-y) * (f y-g y)^2 + B * kernel n (x-y)) := by
    refine integral_mono (((int_kernel_left n hf x).const_mul _).sub (hk.const_mul _))
      (((int_kernel_left n hi x).add (hk.const_mul _)).const_mul _) ?_
    intro y
    change 2*u * (kernel n (x-y) * f y) - D * kernel n (x-y) ≤
      3 * (kernel n (x-y) * (f y-g y)^2 + B * kernel n (x-y))
    by_cases he : kernel n (x-y) = 0
    · simp [he]
    have hm := mul_le_mul_of_nonneg_left
      (tangent_estimate u (f y) (f x) (g y) (g x) δ (h x y he)) (kernel_nonneg n (x-y))
    unfold B D
    linarith only [hm]
  rw [integral_sub ((int_kernel_left n hf x).const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (int_kernel_left n hi x) (hk.const_mul _), integral_const_mul,
    kernel_unit_left, mul_one, mul_one] at ht
  unfold B D u smoothen at *
  linarith only [ht]

theorem smoothen_integral_error (n : ℕ) {f : Torus d → ℝ} (hf : Integrable f)
    (g : Torus d → ℝ) (hi : Integrable (fun x => (f x - g x)^2)) {δ : ℝ}
    (h : ∀ x y, kernel n (x-y) ≠ 0 → |g y - g x| ≤ δ) :
    (∫ x, (smoothen n f x - f x)^2) ≤ 3 * (2 * (∫ x, (f x-g x)^2) + δ^2) := by
  have hc : Integrable (fun x => δ^2 + (f x-g x)^2) :=
    (integrable_const _).add hi
  have hm := smoothen_integrable n hi
  have hr : Integrable (fun x => 3 * (smoothen n (fun y => (f y-g y)^2) x +
      (δ^2 + (f x-g x)^2))) := (hm.add hc).const_mul _
  have hlo := smoothen_error n hf g hi h
  have hleft : Integrable (fun x => (smoothen n f x - f x)^2) := by
    refine hr.mono' (((smoothen_integrable n hf).aestronglyMeasurable.sub
      hf.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hlo x
  refine (integral_mono hleft hr hlo).trans ?_
  rw [integral_const_mul, integral_add hm hc, smoothen_mean _ hi,
    integral_add (integrable_const _) hi]
  simp
  linarith

theorem smoothen_tendsto {f : Torus d → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x, (smoothen n f x - f x)^2) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro ε hε
    let δ := min (ε/12) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ₁ : δ^2 ≤ δ := by nlinarith only [hδ, show δ ≤ 1 from min_le_right _ _]
    obtain ⟨g,hg⟩ := torus_dense hf hδ
    have hi : Integrable (fun x => (f x-g x)^2) :=
      (hf.sub (g.memLp volume ℝ)).integrable_sq
    filter_upwards [uniform_kernel g hδ] with n hn
    refine (smoothen_integral_error n (hf.integrable (by norm_num)) g hi hn).trans_lt ?_
    linarith only [hg,hδ₁,hε,show δ ≤ ε/12 from min_le_left _ _]

end Milton.Elastic.Mollify
