import Milton.Common.Compact
import Milton.Common.RotateCell

/-!
The local crystal hypotheses are literal measurability of the rotation
entries and positive definiteness in crystal coordinates. These give a
measurable paired field, a uniform bound independent of texture, and
stability under volume-preserving maps of the torus.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace Matrix

variable {d : ℕ} {C S : Tensor d}

private theorem continuous_pull_eval {Y : Type*} [TopologicalSpace Y]
    {R : Y → Mat d} {F : Y → V d}
    (hR : ∀ i j, Continuous fun y => R y i j) (hF : Continuous F) :
    Continuous (fun y => pullback (R y) (F y)) := by
  have he (i j : Fin d) : Continuous (fun y => (F y).val (i,j)) :=
    (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp hF)
  have hg (i j : Fin d) : Continuous (fun y =>
      ∑ k, ∑ l, R y k i * (F y).val (k,l) * R y l j) :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      ((hR k i).mul (he k l)).mul (hR l j)
  have hp : Continuous fun y ij => (pullback (R y) (F y)).val ij :=
    continuous_pi fun ij => ((hg ij.1 ij.2).add (hg ij.2 ij.1)).div_const 2
  have hv : Continuous fun y => (pullback (R y) (F y)).val :=
    (PiLp.continuous_toLp 2 _).comp hp
  exact hv.subtype_mk _

/-- In finite dimensions continuity on each input gives continuity
in operator norm. -/
theorem continuous_tensor_of_eval {Y : Type*} [TopologicalSpace Y]
    {A : Y → Tensor d} (hA : ∀ F, Continuous fun y => A y F) : Continuous A := by
  let B := Module.finBasis ℝ (V d)
  let L : (Fin (Module.finrank ℝ (V d)) → V d) ≃ₗ[ℝ] Tensor d :=
    (B.constr ℝ).trans LinearMap.toContinuousLinearMap
  have h : Continuous (fun y => L (fun i => A y (B i))) :=
    L.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun i => hA _)
  have he : (fun y => L (fun i => A y (B i))) = A := by
    funext y
    change LinearMap.toContinuousLinearMap (B.constr ℝ fun i => (A y).toLinearMap (B i)) = A y
    rw [B.constr_self]
    rfl
  rwa [he] at h

private def basisMap (d : ℕ) :
    (Fin (Module.finrank ℝ (V d)) → V d) ≃ₗ[ℝ] Tensor d :=
  ((Module.finBasis ℝ (V d)).constr ℝ).trans LinearMap.toContinuousLinearMap

private theorem basisMap_eval (A : Tensor d) :
    basisMap d (fun i => A (Module.finBasis ℝ (V d) i)) = A := by
  let B := Module.finBasis ℝ (V d)
  change LinearMap.toContinuousLinearMap (B.constr ℝ fun i => A.toLinearMap (B i)) = A
  rw [B.constr_self]
  rfl

private def rotateArray (C : Tensor d) (r : Array₂ d) : Tensor d :=
  basisMap d (fun i =>
    pullback (Matrix.of r)ᵀ (C (pullback (Matrix.of r) (Module.finBasis ℝ (V d) i))))

private theorem rotateArray_continuous (C : Tensor d) : Continuous (rotateArray C) := by
  have hv (i j : Fin d) : Continuous (fun r : Array₂ d => Matrix.of r i j) :=
    (continuous_apply j).comp (continuous_apply i)
  apply (basisMap d).toLinearMap.continuous_of_finiteDimensional.comp
  apply continuous_pi
  intro i
  exact continuous_pull_eval (fun i j => hv j i)
    (C.continuous.comp (continuous_pull_eval hv continuous_const))

private theorem rotateArray_eq (C : Tensor d) (R : Mat d) (hR : rotation R) :
    rotateArray C (fun i j => R i j) = turn R hR C :=
  basisMap_eval (turn R hR C)

private theorem measurable_turn {R : T d → Mat d} (C : Tensor d) (hR : ∀ x, rotation (R x))
    (hm : ∀ i j, AEStronglyMeasurable (fun x => R x i j) volume) :
    AEStronglyMeasurable (fun x => turn (R x) (hR x) C) volume := by
  have hmU : AEMeasurable (fun x i j => R x i j) volume :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (hm i j).aemeasurable
  have hc := (rotateArray_continuous C).comp_aestronglyMeasurable hmU.aestronglyMeasurable
  exact hc.congr (Filter.Eventually.of_forall fun x => rotateArray_eq C (R x) (hR x))

theorem crystal_stable (C S : Tensor d) : Stable (crystal C S) := by
  rintro W ⟨R,hR,hm,rfl⟩ φ hφ
  exact ⟨R ∘ φ, fun x => hR _, fun i j => (hm i j).comp_measurePreserving hφ, rfl⟩

theorem crystal_good (hp : inverses C S) {W : Density d} (hW : crystal C S W) :
    Good W (max 1 (max ‖C‖ ‖S‖)) := by
  obtain ⟨R,hR,hm,rfl⟩ := hW
  refine ⟨le_max_left .., fun x => turnPair (R x) (hR x) (C,S),
    (measurable_turn C hR hm).prodMk (measurable_turn S hR hm), fun x => ?_, ?_⟩
  · refine ⟨inverses_turn (hR x) hp, fun σ F => ?_⟩
    rw [pick_turnPair, quad_turn]
    have h := inverses_bracket hp σ (pullback (R x) F)
    rwa [(hR x).norm_pullback] at h
  · intro σ x F
    rw [pick_turnPair, quad_turn]
    cases σ <;> rfl

theorem crystal_good_stable (hp : inverses C S) :
    (∃ h, ∀ W, crystal C S W → Good W h) ∧ Stable (crystal C S) :=
  ⟨⟨_, fun _ hW => crystal_good hp hW⟩, crystal_stable C S⟩

end Milton.Bounds
