import Milton.P8.RigidOrbits

/-!
Coordinatewise periodic Lipschitz extension. All estimates are taken
in the supremum norm on real coordinate space. The data are a relation
so overlapping body prescriptions do not require a tie-breaking rule.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set Metric
open scoped NNReal

variable {d N : ℕ} {D : X d → X d → Prop} {K : ℝ≥0} {x y v w : X d}

def Consistent (K : ℝ≥0) (D : X d → X d → Prop) : Prop :=
  ∀ x v, D x v → ∀ y w, D y w → dist v w ≤ K * dist x y

def cones (D : X d → X d → Prop) (K : ℝ≥0) (x : X d) (i : Fin d) : Set ℝ :=
  {t | ∃ y v, D y v ∧ t = v i + K * dist x y}

def extend (D : X d → X d → Prop) (K : ℝ≥0) (x : X d) : X d :=
  fun i => sInf (cones D K x i)

theorem Consistent.cone_bound (h : Consistent K D) (hy : D y v) (x : X d) (i : Fin d) :
    v i - K * dist y x ∈ lowerBounds (cones D K x i) := by
  rintro t ⟨z,w,hz,rfl⟩
  have hvw : v i - w i ≤ K * dist y z := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (v-w) i).trans (by rw [← dist_eq_norm]; exact h y v hy z w hz)
  linarith only [hvw,mul_le_mul_of_nonneg_left (dist_triangle y x z) K.coe_nonneg]

theorem Consistent.extend_eq (h : Consistent K D) (hy : D y v) : extend D K y = v := by
  ext i
  have hb := h.cone_bound hy y i
  simp only [dist_self,mul_zero,sub_zero] at hb
  have hm : v i ∈ cones D K y i := ⟨y,v,hy,by simp⟩
  exact (csInf_le ⟨_,hb⟩ hm).antisymm (le_csInf ⟨_,hm⟩ (fun _ h' => hb h'))

theorem Consistent.extend_le (h : Consistent K D) (hne : ∃ x v, D x v)
    (x y : X d) (i : Fin d) :
    extend D K x i - extend D K y i ≤ K * dist x y := by
  obtain ⟨z,w,hz⟩ := hne
  rw [sub_le_comm]
  apply le_csInf (s := cones D K y i) ⟨_,z,w,hz,rfl⟩
  rintro t ⟨a,u,ha,rfl⟩
  have hxu : extend D K x i ≤ u i + K * dist x a :=
    csInf_le ⟨_,h.cone_bound hz x i⟩ ⟨a,u,ha,rfl⟩
  linarith only [hxu,mul_le_mul_of_nonneg_left (dist_triangle x y a) K.coe_nonneg]

theorem Consistent.extend_lip (h : Consistent K D) (hne : ∃ x v, D x v) :
    LipschitzWith K (extend D K) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← dist_eq_norm x y,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_sub_le_iff]
  exact ⟨h.extend_le hne x y i,by rw [dist_comm]; exact h.extend_le hne y x i⟩

theorem grid_extension (h : Consistent K D) (hp : OnGrid N D) :
    ∃ f : X d → X d, OnGrid N f ∧ LipschitzWith K f ∧ ∀ x v, D x v → f x = v := by
  by_cases hne : ∃ x v, D x v
  · refine ⟨extend D K,?_,h.extend_lip hne,fun _ _ he => h.extend_eq he⟩
    intro z x
    ext i
    unfold extend
    apply congrArg sInf
    ext t
    constructor
    · rintro ⟨y,v,hy,rfl⟩
      have hsub : D (y - periodVec N z) v := by
        have he := hp z (y - periodVec N z)
        rw [sub_add_cancel] at he
        rwa [← he]
      exact ⟨_,v,hsub,by rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]⟩
    · rintro ⟨y,v,hy,rfl⟩
      exact ⟨y + periodVec N z,v,by rwa [hp z y],by rw [dist_add_right]⟩
  · refine ⟨fun _ => 0,fun _ _ => rfl,?_,fun x v hx => (hne ⟨x,v,hx⟩).elim⟩
    exact lipschitzWith_iff_norm_sub_le.mpr fun x y => by simp; positivity

end Milton.P8.Rigid
