import Milton.Defs.Elastic
import Mathlib.Analysis.Analytic.Basic

/-! Problem 8, continuation. A single measurable planar cell and
lattice are held fixed throughout. Rigid response takes the compliance
of the solid as input. The continuation takes values in the actual
tensor space with the operator norm. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Filter Set Topology

def planarCofactor (J : Tensor 2) : Prop :=
  ∀ (F : V 2) (i j : Fin 2),
    (J F).val (i,j) = (if i = j then trace F else 0) - F.val (i,j)

def rigidContinuation (c : Cell 2) (J C : Tensor 2) : Prop :=
  let D := J.comp (C.inverse.comp J)
  ∃ (T : Tensor 2) (R : ℝ → Tensor 2), response c .void C T ∧
    AnalyticOnNhd ℝ R (Ioi 0) ∧
    (∀ᶠ t in atTop,
      let K := t • D - J
      pd K ∧ ∃ A : Tensor 2, response c .rigid K.inverse A ∧
        IsUnit (1 + J.comp A) ∧ R t = t • A.comp (1 + J.comp A).inverse) ∧
    (∀ s t, 0 < s → s ≤ t → psd (R t - R s)) ∧
    Tendsto R (𝓝[>] 0) (𝓝 (J.comp (T.comp J)))

def bulkDataDetermineVoid : Prop :=
  ∀ c c' : Cell 2, ∀ m : ℝ, 0 < m → ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ Ioi 0 →
    (∀ k ∈ U, ∃ C A : Tensor 2, isotropic C k m ∧
      response c .rigid C.inverse A ∧ response c' .rigid C.inverse A) →
    ∀ C : Tensor 2, pd C → ∀ k μ, isotropic C k μ →
      ∃ T : Tensor 2, response c .void C T ∧ response c' .void C T

def Theorem870 : Prop :=
  (∃ J : Tensor 2, planarCofactor J ∧
    ∀ c : Cell 2, ∀ C : Tensor 2, pd C → rigidContinuation c J C) ∧
  bulkDataDetermineVoid

end Milton.P8
