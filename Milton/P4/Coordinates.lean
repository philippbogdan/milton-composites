import Milton.Defs.P6Cell
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith

/-! A centred closed box and its half-open representative on the
unit three-torus. The coordinate map doubles lengths. -/
noncomputable section
namespace Milton.P4.Potential
open Milton.P6 MeasureTheory Set UnitAddTorus
open scoped Milton.P6 InnerProductSpace

abbrev X := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def cube : Set X := Icc (fun _ => -1) (fun _ => 1)
def left : X := fun _ => -1/2
def box : Set X := {x | ∀ i, x i ∈ Ioc (left i) (left i + 1)}
def rep (x : T) : X := (measurableEquivPiIoc left x).val
def q (x : T) : X := (2 : ℝ) • rep x

theorem rep_mem (x : T) : rep x ∈ box := (measurableEquivPiIoc left x).property

theorem rep_measurable : Measurable rep :=
  measurable_subtype_coe.comp (measurableEquivPiIoc left).measurable

theorem q_measurable : Measurable q := rep_measurable.const_smul (2 : ℝ)

theorem q_mem (x : T) : q x ∈ cube := by
  have hi (i) := rep_mem x i
  constructor <;> intro i <;>
    specialize hi i <;>
    simp only [q, Pi.smul_apply, left, smul_eq_mul, Set.mem_Ioc] at hi ⊢ <;> linarith

theorem box_pi : box = univ.pi (fun i => Ioc (left i) (left i + 1)) := by
  ext x
  exact Set.mem_univ_pi.symm

theorem box_measurable : MeasurableSet box := by
  rw [box_pi]
  exact .univ_pi fun i => measurableSet_Ioc

theorem rep_measurePreserving :
    MeasurePreserving rep volume (volume.restrict box) := by
  refine ⟨rep_measurable, ?_⟩
  change Measure.map (Subtype.val ∘ (measurableEquivPiIoc left)) volume = _
  rw [← Measure.map_map measurable_subtype_coe (measurableEquivPiIoc left).measurable,
    (measurePreserving_equivPiIoc left).map_eq]
  have h := (MeasurableEmbedding.subtype_coe box_measurable).map_comap volume
  rw [Subtype.range_coe] at h
  exact h

theorem volume_q (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1) :
    volume.real {x : T | ‖q x‖ < δ} = δ ^ 3 := by
  let s : Set X := univ.pi fun _ => Ioo (-δ/2) (δ/2)
  have hs : MeasurableSet s := .univ_pi fun i => measurableSet_Ioo
  have hb : s ⊆ box := by
    intro x hx i
    have hi := Set.mem_univ_pi.mp hx i
    simp only [mem_Ioo, mem_Ioc, left] at hi ⊢
    constructor <;> linarith
  have he : {x : T | ‖q x‖ < δ} = rep ⁻¹' s := by
    ext x
    rw [Set.mem_ofPred_eq, pi_norm_lt_iff hδ, Set.mem_preimage, Set.mem_univ_pi]
    apply forall_congr'
    intro i
    simp only [q, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  rw [he, rep_measurePreserving.measureReal_preimage hs.nullMeasurableSet,
      measureReal_def, Measure.restrict_apply hs, inter_eq_self_of_subset_left hb]
  change (volume (univ.pi fun _ : Fin 3 => Ioo (-δ/2) (δ/2))).toReal = _
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo, show δ/2 - -δ/2 = δ by ring, ENNReal.toReal_ofReal hδ.le]

def hess (Ψ : X → ℝ) (x : X) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => fderiv ℝ Ψ y (Pi.single j 1)) x (Pi.single i 1)

def Match (Ψ : X → ℝ) : Prop :=
  ∀ (x : X), x ∈ cube → ∀ i : Fin 3, x i = -1 →
    fderiv ℝ Ψ x = fderiv ℝ Ψ (Function.update x i 1)

def Represents (A : T → Mat) (j : Fin 3) (v : W) : Prop :=
  ∀ i, ∀ᵐ x : T, (v i) x = (A x i j : ℂ)

theorem hess_symm {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) (x : X) :
    (hess Ψ x).IsSymm := by
  have hc : ContDiff ℝ 1 (fderiv ℝ Ψ) := h.fderiv_right (by norm_num)
  have hf := hc.differentiable one_ne_zero x
  have hs : IsSymmSndFDerivAt ℝ Ψ x := h.contDiffAt.isSymmSndFDerivAt (by simp)
  apply Matrix.IsSymm.ext
  intro i j
  have hz (k : Fin 3) : fderiv ℝ (fun _ : X => (Pi.single k 1 : X)) x = 0 := by simp
  simp only [hess, Matrix.of_apply, fderiv_clm_apply hf (differentiableAt_const _),
    hz, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs _ _

theorem hess_continuous {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) : Continuous (hess Ψ) := by
  apply continuous_matrix
  intro i j
  have hc : ContDiff ℝ 1 (fderiv ℝ Ψ) := h.fderiv_right (by norm_num)
  have hf : ContDiff ℝ 1 (fun y => fderiv ℝ Ψ y (Pi.single j 1)) := hc.clm_apply contDiff_const
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hess_q_measurable {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) (i j : Fin 3) :
    Measurable (fun x => hess Ψ (q x) i j) := by
  exact ((continuous_apply_apply i j).comp (hess_continuous h)).measurable.comp q_measurable

theorem hess_q_bound {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) (i j : Fin 3) :
    ∃ C : ℝ, ∀ x, |hess Ψ (q x) i j| ≤ C := by
  have he : Continuous (fun y => hess Ψ y i j) := (continuous_apply_apply i j).comp (hess_continuous h)
  obtain ⟨C, hC⟩ := (show IsCompact cube from isCompact_Icc).exists_bound_of_continuousOn
    he.continuousOn
  exact ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC _ (q_mem x)⟩

end Milton.P4.Potential
