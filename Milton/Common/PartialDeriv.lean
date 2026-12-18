import Milton.Common.ElasticCoeff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Calculus in physical coordinates

Scalar coordinate derivatives for the row divergence, double curl and
localization of stresses. All formulas use the physical coordinate basis.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {f g : X d → ℝ} {L : Lattice d}

/-- Partial derivative in the indicated physical coordinate. -/
def partialX (i : Fin d) (f : X d → ℝ) (x : X d) :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialX_contDiff (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialX i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialX_periodic (hf : ContDiff ℝ ∞ f) (hp : periodic L f)
    (i : Fin d) : periodic L (partialX i f) :=
  fun n x => congrArg (fun A : X d →L[ℝ] ℝ => A (Pi.single i 1))
    (periodic_fderiv (hf.differentiable (by simp)) hp n x)

theorem partialX_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : X d) :
    partialX i (fun z => f z + g z) x = partialX i f x + partialX i g x := by
  unfold partialX
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem partialX_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : X d) :
    partialX i (fun z => f z - g z) x = partialX i f x - partialX i g x := by
  unfold partialX
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem partialX_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : X d) :
    partialX i (fun z => f z * g z) x = f x * partialX i g x + g x * partialX i f x := by
  unfold partialX
  change fderiv ℝ (f*g) x (Pi.single i 1) = _
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem partialX_const (a : ℝ) (i : Fin d) (x : X d) :
    partialX i (fun _ => a) x = 0 := by
  simp [partialX]

theorem partialX_sum {ι : Type} (t : Finset ι) {u : ι → X d → ℝ}
    (hu : ∀ j ∈ t, ContDiff ℝ ∞ (u j)) (i : Fin d) (x : X d) :
    partialX i (fun z => ∑ j ∈ t, u j z) x = ∑ j ∈ t, partialX i (u j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [partialX]
  | @insert a t h ih =>
    have ha := hu a (Finset.mem_insert_self a t)
    have ht : ∀ j ∈ t, ContDiff ℝ ∞ (u j) := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert h]
    rw [partialX_add ha (ContDiff.sum ht), ih ht]

theorem partialX_twice (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : X d) :
    partialX i (partialX j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold partialX
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const _)]
  simp

theorem partialX_comm (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : X d) :
    partialX i (partialX j f) x = partialX j (partialX i f) x := by
  rw [partialX_twice hf, partialX_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem partialX_congr {x : X d} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialX i f x = partialX i g x := by
  unfold partialX
  rw [h.fderiv_eq]

theorem tsupport_partialX_subset (i : Fin d) (f : X d → ℝ) :
    tsupport (partialX i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra he
  have hz := notMem_tsupport_iff_eventuallyEq.mp he
  exact hx ((partialX_congr hz i).trans (partialX_const 0 i x))

theorem fderiv_eq_sum_partialX (f : X d → ℝ) (x v : X d) :
    fderiv ℝ f x v = ∑ i, v i * partialX i f x := by
  have he : ∑ i, v i • (Pi.single i 1 : X d) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => arg 2; rw [← he]
  simp [partialX, map_sum]

end Milton.Elastic
