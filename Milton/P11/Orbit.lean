import Milton.Common.Periodic.Measure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The triangular lattice with shortest period two. Its rotation
induces an additive automorphism of the normalized torus. Transport
of measurable representatives is included for weak displacements.
-/

noncomputable section
namespace Milton.P11
open MeasureTheory Filter Milton.Elastic UnitAddTorus Set
attribute [local instance] instMeasureSpaceUnitAddCircle

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def tri : Lattice 2 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun u => ![2*u 0 + u 1, Real.sqrt 3 * u 1]
  invFun := fun x => ![(x 0 - x 1 / Real.sqrt 3) / 2, x 1 / Real.sqrt 3]
  map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro a x; ext i; fin_cases i <;> simp <;> ring
  left_inv := by
    intro x
    have hp := sqrt3_pos.ne'
    ext i
    fin_cases i <;> simp [hp]
  right_inv := by
    intro x
    have hp := sqrt3_pos.ne'
    ext i
    fin_cases i <;> simp <;> field_simp
    ring }

theorem tri_apply (u : X 2) : tri u = ![2*u 0 + u 1, Real.sqrt 3 * u 1] := rfl

theorem tri_inv (x : X 2) :
    tri.symm x = ![(x 0 - x 1 / Real.sqrt 3) / 2, x 1 / Real.sqrt 3] := rfl

def turn : Lattice 2 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x => ![(-x 0 - Real.sqrt 3*x 1)/2,(Real.sqrt 3*x 0 - x 1)/2]
  invFun := fun x => ![(-x 0 + Real.sqrt 3*x 1)/2,(-Real.sqrt 3*x 0 - x 1)/2]
  map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro a x; ext i; fin_cases i <;> simp <;> ring
  left_inv := by
    intro x
    ext i
    fin_cases i <;> simp <;> ring_nf <;> rw [sqrt3_sq] <;> ring
  right_inv := by
    intro x
    ext i
    fin_cases i <;> simp <;> ring_nf <;> rw [sqrt3_sq] <;> ring }

theorem turn_apply (x : X 2) :
    turn x = ![(-x 0 - Real.sqrt 3*x 1)/2,(Real.sqrt 3*x 0 - x 1)/2] := rfl
theorem turn_inv (x : X 2) :
    turn.symm x = ![(-x 0 + Real.sqrt 3*x 1)/2,(-Real.sqrt 3*x 0 - x 1)/2] := rfl

theorem turn_twice (x : X 2) : turn (turn x) = turn.symm x := by
  ext i
  fin_cases i <;> simp [turn_apply, turn_inv] <;> ring_nf <;> rw [sqrt3_sq] <;> ring

theorem turn_inv_twice (x : X 2) : turn.symm (turn.symm x) = turn x := by
  rw [← turn_twice x, turn.symm_apply_apply]

theorem turn_tri (u : X 2) : turn (tri u) = tri ![-u 0-u 1,u 0] := by
  ext i
  fin_cases i <;> simp [turn_apply, tri_apply] <;> ring_nf
  rw [sqrt3_sq]
  ring

theorem turn_inv_tri (u : X 2) : turn.symm (tri u) = tri ![u 1,-u 0-u 1] := by
  rw [← turn_twice, turn_tri, turn_tri]
  simp

variable {E : Type*} {f : X 2 → E}

theorem periodic_turn_inv (hp : periodic tri f) : periodic tri (f ∘ turn.symm) := by
  intro n x
  simp only [Function.comp_apply, map_add, turn_inv_tri]
  have h : (![↑(n 1), -(n 0 : ℝ) - n 1] : X 2) =
      fun i => ((![n 1, -n 0 - n 1] i : ℤ) : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact hp _ _

theorem periodic_turn (hp : periodic tri f) : periodic tri (f ∘ turn) := by
  simpa only [Function.comp_def, turn_inv_twice] using periodic_turn_inv (periodic_turn_inv hp)

abbrev Tor := UnitAddTorus (Fin 2)

private def spin : Tor ≃ₜ+ Tor where
  toFun x := ![x 1,-x 0-x 1]
  invFun x := ![-x 0-x 1,x 0]
  left_inv := by intro x; ext i; fin_cases i <;> simp; abel
  right_inv := by intro x; ext i; fin_cases i <;> simp
  map_add' := by intro x y; ext i; fin_cases i <;> simp; abel
  continuous_toFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

local instance torus_haar : Measure.IsAddHaarMeasure (volume : Measure Tor) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin 2 =>
    AddCircle.haarAddCircle (T := 1)))
  infer_instance

private theorem spin_preserving : MeasurePreserving spin := by
  have hm : Measurable spin := spin.continuous.measurable
  let : Measure.IsAddHaarMeasure (Measure.map spin volume) :=
    Measure.isAddHaarMeasure_map volume spin.toAddEquiv.toAddMonoidHom spin.continuous
      spin.surjective (by rw [cocompact_eq_bot]; exact tendsto_bot)
  let K : TopologicalSpace.PositiveCompacts Tor :=
    ⟨⟨univ,isCompact_univ⟩, by simp⟩
  refine ⟨hm,?_⟩
  have h := Measure.addHaarMeasure_unique (Measure.map spin volume) K
  change Measure.map spin volume =
    Measure.map spin volume univ • Measure.addHaarMeasure K at h
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h
  exact h.trans (Measure.addHaarMeasure_unique volume K).symm

private theorem rep_eq (hp : periodic tri f) (t : Tor) :
    f (turn.symm (representative tri t)) = f (representative tri (spin t)) := by
  have he (x : X 2) : reducePeriod tri (turn.symm x) = spin (reducePeriod tri x) := by
    have h : tri.symm (turn.symm x) = ![tri.symm x 1, -tri.symm x 0 - tri.symm x 1] := by
      apply tri.injective
      rw [tri.apply_symm_apply]
      simpa only [tri.apply_symm_apply] using turn_inv_tri (tri.symm x)
    funext i
    fin_cases i <;> simp [reducePeriod, h, spin]
  exact hp.eq_of_reducePeriod_eq (by rw [he, reducePeriod_representative,
    reducePeriod_representative])

theorem ae_turn_inv {p : X 2 → Prop} (hp : periodic tri p)
    (h : ∀ᵐ x ∂periodMeasure tri, p x) : ∀ᵐ x ∂periodMeasure tri, p (turn.symm x) := by
  have e := representative_measurableEmbedding tri
  rw [← (representative_measurePreserving tri).map_eq, e.ae_map_iff] at h ⊢
  simp_rw [rep_eq hp]
  exact spin_preserving.quasiMeasurePreserving.ae h

theorem memLp_turn_inv [NormedAddCommGroup E] (hp : periodic tri f)
    (h : MemLp f 2 (periodMeasure tri)) : MemLp (f ∘ turn.symm) 2 (periodMeasure tri) := by
  have e := representative_measurableEmbedding tri
  rw [← (representative_measurePreserving tri).map_eq, e.memLp_map_measure_iff] at h ⊢
  simpa only [Function.comp_def, rep_eq hp] using h.comp_measurePreserving spin_preserving

theorem integral_turn_inv [NormedAddCommGroup E] [NormedSpace ℝ E] (hp : periodic tri f) :
    (∫ x, f (turn.symm x) ∂periodMeasure tri) = ∫ x, f x ∂periodMeasure tri := by
  rw [← integral_representative, ← integral_representative tri f]
  simp_rw [rep_eq hp]
  exact spin_preserving.integral_comp spin.toHomeomorph.measurableEmbedding
    (fun t => f (representative tri t))

end Milton.P11
