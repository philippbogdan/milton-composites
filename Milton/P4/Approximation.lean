import Milton.P4.Sampling
import Milton.P4.Transfer
import Milton.P4.Design
import Milton.P4.HessianProjection
import Milton.P4.Cofactor
import Milton.P4.Dilation

/-!
# Passing from a potential to one finite partition

All masks belong to the reference chamber here. Subtract the constant
means before applying the localized dilation estimates.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix Patch Partition Filter
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius Topology

/-- Comparison data before sampling. -/
structure Comparison (S : Set T) (F K : T → Mat) (η a : ℝ) (A B : Ix → W) (τ : H) : Prop where
  matrix : ∀ i j, ∀ᵐ x : T, A i j x = if x ∈ S then (F x j i:ℂ) else 0
  current : ∀ i j, ∀ᵐ x : T, B i j x = if x ∈ S then (K x j i:ℂ) else 0
  trace : ∀ᵐ x : T, τ x = if x ∈ S then ((F x).trace:ℂ) else 0
  compat : ∀ i, ‖A i - axis i (mask S) - G.starProjection
    (axis i τ - (3:ℝ) • axis i (mask S))‖ ≤ η
  sol : ∀ i, ‖G.starProjection (B i - a • axis i (mask S))‖ ≤ η

variable {L b x c g η a : ℝ} {S D : Set T} {F K : T → Mat} {p : Partition}
   {A B : Ix → W} {τ : H}

theorem column_norm {v w : W} (hη : 0 ≤ η) (h : ∀ i, ‖v i - w i‖ ≤ η) :
    ‖v - w‖ ≤ 3 * η := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hh
  change (∑ i, ‖v i - w i‖^2) ≤ _
  linarith only [hh,sq_nonneg η]

private theorem four_errors {u v w y z : W}
    (h₁ : ‖u-v‖ ≤ 3*η) (h₂ : ‖w-y‖ ≤ 3*η)
    (h₃ : ‖v-z-G.starProjection y‖ ≤ η) :
    ‖u-z-G.starProjection w‖ ≤ 7*η := by
  rw [show u-z-G.starProjection w =
    (u-v)+(v-z-G.starProjection y)-G.starProjection (w-y) by rw [map_sub]; abel]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₃))
    ((proj_norm _ _).trans h₂)).trans (by linarith)

theorem Sampled.coarse (hp : Sampled L b g c η η F K D S p)
    (hs : Chamber S) (h : Comparison S F K η a A B τ)
    (hη : 0 < η) (he : 8 * η ≤ b^2/48) : Coarse L b p := by
  refine ⟨hp.clean, by rw [hp.reg]; exact hs, ?_, ?_⟩
  · intro i
    rw [hp.reg]
    have hv : ‖p.field Label.F i - A i‖ ≤ 3 * η :=
      column_norm hη.le fun j => (hp.matrix i j).norm hη.le (h.matrix i j)
    have hw : ‖axis i (p.scalar (fun l => l.F.trace)) - (3:ℝ) • axis i (mask S) -
        (axis i τ - (3:ℝ) • axis i (mask S))‖ ≤ 3*η := by
      rw [sub_sub_sub_cancel_right, ← map_sub, LinearIsometry.norm_map]
      exact hp.trace.norm (by positivity) h.trace
    exact (four_errors hv hw (h.compat i)).trans (by linarith)
  · obtain ⟨V,hv,hw⟩ := hp.comparison
    refine ⟨a,fun i => ?_⟩
    have hv' := column_norm (show 0 ≤ 2*η by positivity)
      (v := V i) (w := B i) fun j => (hv i j).norm (by positivity) (h.current i j)
    rw [hp.reg,show p.field Label.U i - a • axis i (mask S) =
      (p.field Label.U i-V i) + (V i-B i) + (B i-a • axis i (mask S)) by abel, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add (hw i)
      ((proj_norm _ _).trans hv'))) (h.sol i)).trans (by linarith)

theorem mean_zero_grad {v : W} (h : v ∈ G) : mean v = 0 := by
  funext i
  rw [mean_inner]
  exact (Submodule.mem_orthogonal' _ _).mp (axis_mode_zero_mem i) _ h

theorem grad_trace (v : Ix → W) (hv : ∀ i, v i ∈ G) (i : Ix) :
    mean (axis i (∑ j, v j j) - v i) = 0 := by
  funext j
  rw [mean_inner,inner_sub_right,← mean_inner (v i),mean_zero_grad (hv i),Pi.zero_apply,sub_zero]
  have h (k : Ix) : ⟪mode 0, v k k⟫_ℂ = 0 := by
    have hh := congrFun (mean_zero_grad (hv k)) k
    rw [mean_inner, Potential.axis_inner] at hh
    exact hh
  rw [Potential.axis_inner, axis_apply]
  by_cases he : j = i <;> simp [he, inner_sum, h]

theorem trace_represents {G₀ : T → Mat} {v : Ix → W}
    (h : ∀ i, Potential.Represents G₀ i (v i)) :
    ∀ᵐ x : T, (∑ j, v j j : H) x = ((G₀ x).trace : ℂ) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => v j j),
    eventually_all.mpr fun j => h j j] with x hx hy
  simp only [hx, Finset.sum_apply, hy, Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]

theorem copy_axis (hs : MeasurableSet S) (n : ℕ) (w : H) (i : Ix) :
    copies hs 0 n (axis i w) = axis i (tile hs 0 n w) := by
  apply PiLp.ext
  intro j
  change tile hs 0 n (axis i w j) = _
  by_cases h : j = i <;> simp [h,axis_apply]

theorem copy_dir (hs : MeasurableSet S) (n : ℕ) (i : Ix) :
    copies hs 0 n (dir i) = axis i (mask S) := by
  rw [dir, load_basis, copy_axis, tile_zero]

theorem copy_pair (hs : MeasurableSet S) {v : W} {w : H} (i : Ix)
    (hv : v ∈ G) (hd : axis i w - v ∈ Gᗮ) (hm : mean (axis i w - v) = 0) :
    Tendsto (fun n => copies hs 0 n v - G.starProjection (axis i (tile hs 0 n w)))
      atTop (𝓝 0) := by
  have h := (copies_grad hs (fun _ => 0) hv).sub (copies_div hs (fun _ => 0) hd hm)
  simpa only [map_sub, Submodule.starProjection_orthogonal_val, copy_axis, sub_sub_sub_cancel_right,
    sub_zero] using h

def dilated (n : ℕ) (x : T) := (n+1) • x + (0:T)

theorem copy_values (hs : MeasurableSet S) (n : ℕ) {G₀ : T → Mat}
    {v : W} {i : Ix} (hv : Potential.Represents G₀ i v) (j : Ix) :
    ∀ᵐ x : T, copies hs 0 n v j x =
      if x ∈ S then (G₀ (dilated n x) j i:ℂ) else 0 := by
  filter_upwards [copies_ae hs 0 n v j,
    (dilate_preserving 0 n).quasiMeasurePreserving.ae (hv j)] with x hx hy
  exact hx.trans (by rw [hy]; rfl)

private theorem unit_values (i j : Ix) :
    ∀ᵐ x : T, dir i j x = ((1:Mat) j i:ℂ) := by
  have h : ∀ᵐ x : T, dir i j x = basis i j := Lp.coeFn_const 2 (volume : Measure T) _
  simpa [basis_apply, Matrix.one_apply,apply_ite] using h

private theorem matrix_values {ψ : Vec → ℝ} {v : W} {i : Ix}
    (hv : Potential.Represents (fun x => Potential.hess ψ (Potential.q x)) i v) :
    Potential.Represents (fun x => gradientMatrix ψ (Potential.q x)) i (v + dir i) := by
  intro j
  change ∀ᵐ x : T, (v j + dir i j) x = _
  filter_upwards [hv j, unit_values i j, Lp.coeFn_add (v j) (dir i j)] with x hx hy hz
  rw [hz, Pi.add_apply, hx, hy, gradientMatrix, Matrix.add_apply, Complex.ofReal_add, add_comm]

private theorem current_values {ψ : Vec → ℝ} {v : W} {i : Ix}
    (κ α : ℝ) (hv : Potential.Represents
      (fun x => (Potential.hess ψ (Potential.q x)).adjugate) i v) :
    Potential.Represents (fun x => κ • stress α (gradientMatrix ψ (Potential.q x))) i
      ((-κ) • v + (κ*α) • dir i) := by
  rw [← ofReal_smul, ← ofReal_smul]
  intro j
  change ∀ᵐ x : T, (((-κ:ℝ):ℂ) • v j + ((κ*α:ℝ):ℂ) • dir i j) x = _
  filter_upwards [hv j, unit_values i j, Lp.coeFn_smul ((-κ:ℝ):ℂ) (v j),
    Lp.coeFn_smul ((κ*α:ℝ):ℂ) (dir i j),
    Lp.coeFn_add (((-κ:ℝ):ℂ) • v j) (((κ*α:ℝ):ℂ) • dir i j)] with x hvx he ha hb h
  rw [h,Pi.add_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,hvx,he]
  simp only [smul_eq_mul,gradientMatrix,
    stress,add_sub_cancel_left,Matrix.smul_apply,Matrix.sub_apply,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_sub]
  ring

private theorem trace_offset {ψ : Vec → ℝ} {τ : H}
    (ht : ∀ᵐ x : T, τ x = ((Potential.hess ψ (Potential.q x)).trace:ℂ)) :
    ∀ᵐ x : T, (τ + (3:ℝ) • mode 0 : H) x = ((gradientMatrix ψ (Potential.q x)).trace:ℂ) := by
  have hm : ∀ᵐ x : T, mode 0 x = 1 := by
    rw [mode_zero]
    exact Lp.coeFn_const 2 (volume : Measure T) _
  filter_upwards [ht,hm,Lp.coeFn_smul (3:ℝ) (mode 0),Lp.coeFn_add τ ((3:ℝ) • mode 0)]
    with x hx he hs ha
  rw [ha,Pi.add_apply,hx,hs,Pi.smul_apply,he,gradientMatrix,trace_add,trace_one]
  norm_num [Complex.real_smul]
  ring

theorem localize {v w : Ix → W} {t : H}
    (hs : MeasurableSet S) (hη : 0 < η)
    (hv : ∀ i, v i ∈ G) (hw : ∀ i, w i ∈ Gᗮ) (h₂ : ∀ i, mean (w i) = 0)
    (hproj : ∀ i, G.starProjection (axis i t) = v i)
    (hF : ∀ i, Potential.Represents F i (v i + dir i))
    (hK : ∀ i, Potential.Represents K i (w i + a • dir i))
    (ht : ∀ᵐ x : T, (t + (3:ℝ) • mode 0 : H) x = ((F x).trace:ℂ))
    (hmean : ∀ i, mean (axis i t - v i) = 0) :
    ∀ᶠ n : ℕ in atTop, ∃ A B τ, Comparison S (F ∘ dilated n) (K ∘ dilated n) η a A B τ := by
  have h₁ (i : Ix) : axis i t - v i ∈ Gᗮ := by
    rw [← hproj i]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hn : ∀ᶠ n : ℕ in atTop, ∀ i : Ix,
      ‖copies hs 0 n (v i) - G.starProjection (axis i (tile hs 0 n t))‖ ≤ η := by
    refine eventually_all.mpr fun i => ?_
    have hh := copy_pair hs i (hv i) (h₁ i) (hmean i)
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp hh η hη).mono (fun _ h => h.le)
  have hz : ∀ᶠ n : ℕ in atTop, ∀ i : Ix,
      ‖G.starProjection (copies hs 0 n (w i))‖ ≤ η := by
    refine eventually_all.mpr fun i => ?_
    have hh := copies_div hs (fun _ => 0) (hw i) (h₂ i)
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp hh η hη).mono (fun _ h => h.le)
  filter_upwards [hn,hz] with n hn hz
  refine ⟨fun i => copies hs 0 n (v i + dir i),
    fun i => copies hs 0 n (w i + a • dir i),
    tile hs 0 n (t + (3:ℝ) • mode 0),
    fun i => copy_values hs n (hF i),
    fun i => copy_values hs n (hK i), ?_, ?_, ?_⟩
  · filter_upwards [tile_ae hs 0 n (t + (3:ℝ) • mode 0),
      (dilate_preserving 0 n).quasiMeasurePreserving.ae ht] with x hx hy
    exact hx.trans (by rw [hy]; rfl)
  · intro i
    have he : axis i ((3:ℝ) • mask S) = (3:ℝ) • axis i (mask S) :=
      (axis i).map_smul_of_tower (3:ℝ) _
    rw [map_add, copy_dir, add_sub_cancel_right, map_add, (tile hs 0 n).map_smul_of_tower, tile_zero,
      map_add, he, add_sub_cancel_right]
    exact hn i
  · intro i
    rw [map_add, (copies hs 0 n).map_smul_of_tower, copy_dir, add_sub_cancel_right]
    exact hz i


theorem calibrate {ψ : Vec → ℝ} (hy : ContDiff ℝ 2 ψ) (hm : Potential.Match ψ)
    (κ α : ℝ) (hs : MeasurableSet S) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ A B τ, Comparison S
      (gradientMatrix ψ ∘ (Potential.q ∘ dilated n))
      ((fun z => κ • stress α (gradientMatrix ψ z)) ∘ (Potential.q ∘ dilated n))
      η (κ*α) A B τ := by
  choose v hv hr using Potential.gradient hy hm
  choose w hw hrw hw' using Potential.cofactor hy hm
  let t := ∑ i : Ix, v i i
  have ht := trace_represents hr
  have hproj (i : Ix) : G.starProjection (axis i t) = v i :=
    hessian_projection (fun x => Potential.hess_symm hy (Potential.q x)) v hv hr t ht i
  have h₂ (i : Ix) : mean ((-κ) • w i) = 0 := by
    funext j
    rw [← ofReal_smul, mean_smul, hw', Pi.zero_apply, mul_zero]
  exact localize (F := fun x => gradientMatrix ψ (Potential.q x))
    (K := fun x => κ • stress α (gradientMatrix ψ (Potential.q x))) hs hη
    hv (fun i => smul_div (hw i) (-κ)) h₂ hproj
    (fun i => matrix_values (hr i)) (fun i => current_values κ α (hrw i))
    (trace_offset ht) (grad_trace v hv)

theorem chamber_mass (hs : Chamber S) (hm : MeasurableSet S) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∀ᶠ n : ℕ in atTop, ρ^3/96 ≤ volume.real
      (S ∩ {x : T | ‖Potential.q (dilated n x)‖ < ρ}) := by
  let R := {x : T | ‖Potential.q x‖ < ρ}
  have hr : MeasurableSet R := measurableSet_lt Potential.q_measurable.norm measurable_const
  let f := R.indicator (fun _ => (1:ℝ))
  have hf : Integrable f volume := (integrable_const _).indicator hr
  have hv : (∫ x, f x) = ρ^3 := by
    unfold f
    rw [integral_indicator hr, setIntegral_const, smul_eq_mul, mul_one]
    exact Potential.volume_q ρ hρ hρ'
  have hg := copies_integral hm (fun _ => 0) f hf
  rw [hv, volume_chamber hs hm] at hg
  have he : ρ^3/96 < 1/48 * ρ^3 := by nlinarith [pow_pos hρ 3]
  filter_upwards [hg.eventually (lt_mem_nhds he)] with n hn
  let D := {x : T | ‖Potential.q (dilated n x)‖ < ρ}
  have hd : MeasurableSet D := hr.preimage (dilate_preserving 0 n).measurable
  have hh : (∫ x in S, f (dilated n x)) = volume.real (S ∩ D) := by
    change (∫ x in S, D.indicator (fun _ => (1:ℝ)) x) = _
    rw [setIntegral_indicator hd, setIntegral_const, smul_eq_mul, mul_one]
  exact hn.le.trans hh.le

end Milton.P4.Spatial
