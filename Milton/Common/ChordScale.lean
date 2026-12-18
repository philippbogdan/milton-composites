import Milton.Common.ChordSup
import Milton.Common.PhysicalScale

/-!
# Rescaled joint estimate

On every translate of a fixed convex joint scaled by r, the L² norm of
the stress costs at most a constant times r times the L² norm of the load.
The constants are uniform across all the joints of one shape.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {U : Set (X d)} {f : X d → X d} {r : ℝ}

def bodyCopy (a : X d) (r : ℝ) (U : Set (X d)) : Set (X d) :=
  (fun x => a + r • x) '' U

theorem bodyCopy_mem {a y : X d} (hr : 0 < r) :
    y ∈ bodyCopy a r U ↔ r⁻¹ • (y - a) ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  · intro h
    exact ⟨_,h,by dsimp only; rw [smul_inv_smul₀ hr.ne', add_comm,sub_add_cancel]⟩

theorem bodyCopy_compact_support {a : X d} (hU : Bornology.IsBounded U)
    (hf : tsupport f ⊆ bodyCopy a r U) : HasCompactSupport f := by
  have hc : Continuous (fun x : X d => a + r • x) := by fun_prop
  exact (hU.isCompact_closure.image hc).of_isClosed_subset (isClosed_tsupport _)
    (hf.trans (image_mono subset_closure))

theorem integral_bodyCopy (a : X d) (hr : 0 < r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X d → E) :
    (∫ x, f x) = (r^d) • ∫ x, f (a + r • x) := by
  rw [← integral_add_left_eq_self f a]
  exact integral_scale hr (fun x => f (a+x))

namespace Chord

theorem moment_copy (a : X d) (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hz : (∫ x, f x) = 0) (i j : Fin d) :
    M f i j = r^d * (r * M (fun x => f (a + r • x)) i j) := by
  have h := (plus (u := fun x => f x j) (contDiff_pi.mp hf j).continuous
    (hc.comp_left (g := fun x : X d => x j) rfl)
    (f_coordinate_zero hf hc hz j) a i).2
  unfold M
  rw [← h, integral_scale hr (fun v => v i * f (a+v) j)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]

def copyStress (a : X d) (r : ℝ) (σ : Field d) : Field d :=
  fun x => r • σ (r⁻¹ • (x-a))

theorem copyStress_support {σ : Field d} {a : X d} (hr : 0 < r)
    (hs : tsupport σ ⊆ U) : tsupport (copyStress a r σ) ⊆ bodyCopy a r U := by
  have h : tsupport (copyStress a r σ) ⊆ tsupport (fun x => σ (r⁻¹ • (x-a))) := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [copyStress,h])
  exact fun _ hx => (bodyCopy_mem hr).mpr (hs (tsupport_preimage_subset
    (f := σ) (g := fun x => r⁻¹ • (x-a)) (by fun_prop) (h hx)))

theorem copyStress_deriv {σ : Field d} (a : X d) (hr : 0 < r)
    (hs : ContDiff ℝ ∞ σ) (x : X d) (i j : Fin d) :
    partialX j (entryFn (copyStress a r σ) i j) x =
      partialX j (entryFn σ i j) (r⁻¹ • (x-a)) := by
  let p := entryFn σ i j
  have hp : ContDiff ℝ ∞ p := contDiff_coeff hs i j
  have hu : HasFDerivAt (fun y => r⁻¹ • (y-a))
      (r⁻¹ • ContinuousLinearMap.id ℝ (X d)) x :=
    ((hasFDerivAt_id x).sub_const a).fun_const_smul _
  have hd := (hp.differentiable (by simp) (r⁻¹ • (x-a))).hasFDerivAt.comp x hu
  change fderiv ℝ (fun y => r • (p ∘ (fun v => r⁻¹ • (v-a))) y) x (Pi.single j 1) =
    fderiv ℝ p (r⁻¹ • (x-a)) (Pi.single j 1)
  rw [(hd.fun_const_smul r).fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_inv_smul₀ hr.ne']

theorem copyStress_cost (a : X d) (hr : 0 < r) (σ : Field d) :
    (∫ x, ‖copyStress a r σ x‖^2) = r^d * (r^2 * ∫ x, ‖σ x‖^2) := by
  rw [integral_bodyCopy a hr (fun x => ‖copyStress a r σ x‖^2)]
  simp only [copyStress, add_sub_cancel_left, inv_smul_smul₀ hr.ne',
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul, integral_const_mul]

theorem copy_load (hb : Bornology.IsBounded U) (a : X d) (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ bodyCopy a r U) (hz : (∫ x, f x) = 0)
    (hm : ∀ i j, M f i j = M f j i) :
    let g := fun x => f (a + r • x)
    ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧ (∫ x, g x) = 0 ∧ ∀ i j, M g i j = M g j i := by
  let g (x : X d) := f (a + r • x)
  have hc' := bodyCopy_compact_support hb hsf
  have hg : ContDiff ℝ ∞ g := hf.comp (by fun_prop)
  have hsg : tsupport g ⊆ U := by
    intro x hx
    have hmem := (bodyCopy_mem hr).mp (hsf (tsupport_preimage_subset
      (f := f) (g := fun x => a + r • x) (by fun_prop) hx))
    rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at hmem
  have hgz : (∫ x, g x) = 0 := by
    have h0 : (r^d) • (∫ x, g x) = 0 := (integral_bodyCopy a hr f).symm.trans hz
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero d hr.ne')
  have hgm (i j : Fin d) : M g i j = M g j i := by
    have he : M f i j = M f j i := hm i j
    rw [moment_copy a hr hf hc' hz i j, moment_copy a hr hf hc' hz j i] at he
    exact mul_left_cancel₀ hr.ne' (mul_left_cancel₀ (pow_ne_zero d hr.ne') he)
  exact ⟨hg,hsg,hgz,hgm⟩

end Chord

open Chord in
theorem chord_correction_scaled (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : Convex ℝ U) (hn : U.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : X d) (r : ℝ), 0 < r → ∀ f : X d → X d,
      ContDiff ℝ ∞ f → tsupport f ⊆ bodyCopy a r U → (∫ x, f x) = 0 →
      (∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ bodyCopy a r U ∧
        (∀ x i, ∑ j, partialX j (entryFn τ i j) x = f x i) ∧
        (∫ x, ‖τ x‖ ^ 2) ≤ C * r^2 * (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := chord_correction ho hb hc hn
  refine ⟨C,hC,fun a r hr f hf hsf hz hm => ?_⟩
  let g (x : X d) := f (a + r • x)
  obtain ⟨hg,hsg,hgz,hgm⟩ := copy_load hb a hr hf hsf hz hm
  obtain ⟨σ,hs,hss,hd,he⟩ := h g hg hsg hgz hgm
  refine ⟨copyStress a r σ, (hs.comp (show ContDiff ℝ ∞ (fun x : X d => r⁻¹ • (x-a)) by fun_prop)).const_smul r,
    copyStress_support hr hss, fun x i => ?_, ?_⟩
  · simp_rw [copyStress_deriv a hr hs]
    change (∑ j, partialX j (fun z => (σ z).val (i,j)) (r⁻¹ • (x-a))) = _
    rw [hd]
    simp only [g, smul_inv_smul₀ hr.ne', add_comm a, sub_add_cancel]
  · rw [copyStress_cost a hr, integral_bodyCopy a hr (fun x => ‖f x‖^2), smul_eq_mul]
    calc
      _ ≤ r^d * (r^2 * (C * ∫ x, ‖g x‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)
      _ = _ := by unfold g; ring

open Chord in
theorem chord_correction_sup_scaled (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : Convex ℝ U) (hn : U.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : X d) (r : ℝ), 0 < r → ∀ b : ℝ, 0 ≤ b → ∀ f : X d → X d,
      ContDiff ℝ ∞ f → tsupport f ⊆ bodyCopy a r U → (∀ x, ‖f x‖ ≤ b) → (∫ x, f x) = 0 →
      (∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ bodyCopy a r U ∧
        (∀ x i, ∑ j, partialX j (entryFn τ i j) x = f x i) ∧
        ∀ x, ‖τ x‖ ≤ r * (C*b) := by
  obtain ⟨C,hC,h⟩ := chord_correction_sup ho hb hc hn
  refine ⟨C,hC,fun a r hr b hb' f hf hsf hbf hz hm => ?_⟩
  let g (x : X d) := f (a + r • x)
  obtain ⟨hg,hsg,hgz,hgm⟩ := copy_load hb a hr hf hsf hz hm
  obtain ⟨σ,hs,_,hss,hd,he⟩ := h b hb' g hg hsg (fun _ => hbf _) hgz hgm
  refine ⟨copyStress a r σ, (hs.comp (show ContDiff ℝ ∞ (fun x : X d => r⁻¹ • (x-a)) by fun_prop)).const_smul r,
    copyStress_support hr hss, fun x i => ?_, fun x => ?_⟩
  · simp_rw [copyStress_deriv a hr hs]
    change (∑ j, partialX j (fun z => (σ z).val (i,j)) (r⁻¹ • (x-a))) = _
    rw [hd]
    simp only [g, smul_inv_smul₀ hr.ne', add_comm a, sub_add_cancel]
  · rw [copyStress,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (he _) hr.le

end Milton.Elastic

