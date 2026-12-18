import Milton.Common.Rotation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Rotate a full periodic cell, including its reciprocal lattice. The torus
parameter is unchanged. Both signs of the Fourier constraint transform
covariantly, and every load on a given layout sees the same rotation.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace Matrix

variable {d : ℕ} {R : Mat d}

/-- Rotate both stiffness and compliance. -/
def turnPair (R : Mat d) (hR : rotation R) (p : Pair d) : Pair d :=
  (turn R hR p.1, turn R hR p.2)

theorem pick_turnPair (hR : rotation R) (p : Pair d) (σ : Sign) :
    pick (turnPair R hR p) σ = turn R hR (pick p σ) := by
  cases σ <;> rfl

def rotationStable (S : Set (Pair d)) : Prop :=
  ∀ p ∈ S, ∀ (R : Mat d) (hR : rotation R), turnPair R hR p ∈ S

theorem continuous_turnPair (hR : rotation R) : Continuous (turnPair R hR) := by
  unfold turnPair turn
  exact (continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)).prodMk
    (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const))

private def rotVec (R : Mat d) (hR : rotation R) : Lattice d :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := R.mulVecLin
      invFun := Rᵀ.mulVec
      left_inv := by
        intro x
        change Rᵀ *ᵥ R *ᵥ x = x
        rw [Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec]
      right_inv := by
        intro x
        change R *ᵥ Rᵀ *ᵥ x = x
        rw [Matrix.mulVec_mulVec, hR.self_mul_transpose, Matrix.one_mulVec] }

theorem symbol_pullback (hR : rotation R) {σ : Sign} {P : V d} {ν : X d}
    (h : symbol σ ν P) : symbol σ (Rᵀ *ᵥ ν) (pullback R P) := by
  cases σ with
  | plus =>
    obtain ⟨a, ha⟩ := h
    have hm : mat P = (2 : ℝ)⁻¹ • (Matrix.vecMulVec a ν + Matrix.vecMulVec ν a) := by
      refine Matrix.ext fun i j => ?_
      simp [mat_apply, ha i j, Matrix.vecMulVec_apply, div_eq_inv_mul]
    refine ⟨Rᵀ *ᵥ a, fun i j => ?_⟩
    rw [← mat_apply, mat_pullback, hm]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [div_eq_inv_mul]
  | minus =>
    have hm : (mat P) *ᵥ ν = 0 := funext h
    change ∀ i, ((mat (pullback R P)) *ᵥ Rᵀ *ᵥ ν) i = 0
    rw [mat_pullback]
    have hzero : (Rᵀ * mat P * R) *ᵥ (Rᵀ *ᵥ ν) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Rᵀ * mat P),
        hR.self_mul_transpose, Matrix.mul_one, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]
    rw [hzero]
    exact fun _ => rfl

private def pullWave (R : Mat d) (hR : rotation R) : Wave d →ₗ[ℝ] Wave d where
  toFun z x := pull R hR (z x)
  map_add' z y := funext fun x => (pull R hR).map_add (z x) (y x)
  map_smul' r z := funext fun x => (pull R hR).map_smul r (z x)

private theorem trial_pull (hR : rotation R) {K L : Lattice d}
    (he : ∀ k, frequency L k = Rᵀ *ᵥ frequency K k)
    {σ : Sign} {F : V d} {z : Wave d} (hz : trial K σ F z) :
    trial L σ (pullback R F) (fun x => pullback R (z x)) := by
  have hle : modes K σ ≤ (modes L σ).comap (pullWave R hR) := by
    apply Submodule.span_le.mpr
    rintro v ⟨k,b,P,hk,hP,rfl⟩
    apply Submodule.mem_comap.mpr
    apply Submodule.subset_span
    refine ⟨k,b,pullback R P,hk,?_,?_⟩
    · rw [he]
      exact symbol_pullback hR hP
    · exact funext fun x => (pull R hR).map_smul (mode k b x) P
  have hp := Submodule.mem_comap.mp (hle hz)
  rw [map_sub] at hp
  exact hp

def turnDensity (R : Mat d) (W : Density d) : Density d :=
  fun σ x F => W σ x (pullback R F)

theorem effective_turn (hR : rotation R) {K : Lattice d} {W : Density d}
    {p : Pair d} (hp : effective K W p) :
    effective (K.trans (rotVec R hR)) (turnDensity R W) (turnPair R hR p) := by
  refine ⟨inverses_turn hR hp.1, fun σ F => ?_⟩
  rw [pick_turnPair, quad_turn]
  convert hp.2 σ (pullback R F) using 1
  ext r
  constructor
  · rintro ⟨z, hz, hi, hr⟩
    refine ⟨fun x => pullback R (z x), trial_pull hR ?_ hz, hi, hr⟩
    intro k
    change frequency K k = Rᵀ *ᵥ R *ᵥ frequency K k
    rw [Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec]
  · rintro ⟨z, hz, hi, hr⟩
    refine ⟨fun x => pullback Rᵀ (z x), ?_, ?_, ?_⟩
    · have he : ∀ k, frequency (K.trans (rotVec R hR)) k = (Rᵀ)ᵀ *ᵥ frequency K k := by
        intro k
        rw [Matrix.transpose_transpose]
        rfl
      have ht := trial_pull hR.transpose he hz
      rwa [← pullback_mul, hR.self_mul_transpose, pullback_one] at ht
    · simpa only [turnDensity, ← pullback_mul, hR.1, pullback_one] using hi
    · simpa only [turnDensity, ← pullback_mul, hR.1, pullback_one] using hr

theorem rotationStable_of {A : Family d}
    (hA : ∀ W, A W → ∀ R, rotation R → A (turnDensity R W)) :
    rotationStable (pairs A) := by
  intro p hp R hR
  let s := {p | ∃ K W, A W ∧ effective K W p}
  have h : MapsTo (turnPair R hR) s s := by
    rintro q ⟨K, W, hw, he⟩
    exact ⟨_, _, hA W hw R hR, effective_turn hR he⟩
  exact h.closure (continuous_turnPair hR) hp

theorem rotationStable_twoPhase (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f : ℝ) :
    rotationStable (pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f)) := by
  classical
  apply rotationStable_of
  rintro W ⟨s, hs, hf, rfl⟩ R hR
  refine ⟨s, hs, hf, ?_⟩
  funext σ x F
  simp only [turnDensity, isoCost, hR.inner_pullback, hR.trace_pullback]

theorem rotationStable_crystal (C S : Tensor d) :
    rotationStable (pairs (crystal C S)) := by
  apply rotationStable_of
  rintro W ⟨U, hU, hmeas, rfl⟩ R hR
  refine ⟨fun x => R * U x, fun x => hR.mul (hU x), ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      aestronglyMeasurable_const.mul (hmeas k j)
  · funext σ x F
    rw [turnDensity, pullback_mul]

end Milton.Bounds
