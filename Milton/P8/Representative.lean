import Milton.Defs.Elastic

/-!
A function on the period parallelepiped need only be defined almost
everywhere for L². The cell definitions require an exactly periodic
representative on the cover. Reducing each lattice coordinate modulo one
supplies such a representative without assuming boundary traces.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

def periodPoint (L : Lattice d) (x : X d) : X d :=
  L (fun i => Int.fract (L.symm x i))

theorem periodPoint_periodic (L : Lattice d) : periodic L (periodPoint L) := by
  intro n x
  unfold periodPoint
  simp only [map_add, L.symm_apply_apply, Pi.add_apply, Int.fract_add_intCast]

theorem periodPoint_ae (L : Lattice d) :
    ∀ᵐ x ∂periodMeasure L, periodPoint L x = x := by
  let K := Icc (0 : X d) (fun _ => (1 : ℝ))
  let U : Set (X d) := univ.pi fun _ => Ico (0 : ℝ) 1
  have hu : MeasurableSet U := MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)
  have hk : U ⊆ K := by
    intro x hx
    exact ⟨fun i => (hx i (mem_univ _)).1, fun i => (hx i (mem_univ _)).2.le⟩
  have mK : volume K = 1 := by simp [K, Real.volume_Icc_pi]
  have mU : volume U = 1 := by simp [U, volume_pi_pi, Real.volume_Ico]
  have hm : ∀ᵐ x ∂periodMeasure L, L.symm x ∈ U := by
    unfold periodMeasure
    rw [ae_map_iff L.continuous.measurable.aemeasurable
      (hu.preimage L.symm.continuous.measurable)]
    simp only [L.symm_apply_apply]
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have he : {x | ¬(x ∈ K → x ∈ U)} = K \ U := by
      ext x
      simp
    change volume {x | ¬(x ∈ K → x ∈ U)} = 0
    rw [he, measure_sdiff hk hu.nullMeasurableSet (by simp [mU]), mK, mU, tsub_self]
  filter_upwards [hm] with x hx
  have he : (fun i => Int.fract (L.symm x i)) = L.symm x :=
    funext (fun i => Int.fract_eq_self.mpr (hx i (mem_univ _)))
  unfold periodPoint
  rw [he, L.apply_symm_apply]

theorem periodic_representative {E : Type*} (c : Cell d) (f : X d → E) :
    ∃ g : X d → E, periodic c.lattice g ∧ g =ᵐ[c.avg] f := by
  refine ⟨f ∘ periodPoint c.lattice, fun n x => congrArg f (periodPoint_periodic c.lattice n x),
    ?_⟩
  filter_upwards [periodPoint_ae c.lattice] with x hx
  exact congrArg f hx

end Milton.P8
