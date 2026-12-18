import Milton.P8.RigidAssembly
import Milton.P8.PeriodicExtension

/-!
Local prescriptions for a single allowed load. Every family has
the same spin at its two ends. All comparisons between distinct
nearby steps therefore reduce to the exact endpoint formulas.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology Metric
open scoped NNReal

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {x y v w a p : X d} {H : V d}
variable {D : Network L E b} {e : Active E}

structure Prescription (D : Network L E b) (H : V d) where
  A : Fin k → (X d →L[ℝ] X d)
  f : Active E → X d → X d
  K : ℝ≥0
  lip : ∀ e, LipschitzWith K (f e)
  left : ∀ e x, ‖x‖ ≤ 1/4 → f e x = A e.val.1 (L x) - stretch H (L x)
  right : ∀ e x, ‖x - step e.val.2‖ ≤ 1/4 →
    f e x = A e.val.1 (L (x - step e.val.2)) - stretch H (L (x - step e.val.2))
  rigid : ∀ e, ExactRigid L (D.part e) (fun x => stretch H (L x) + f e x)

theorem Network.prescription (D : Network L E b) (h : ∀ h, Fits L (E h) (b h) H) :
    Nonempty (Prescription D H) := by
  choose A hA he using h
  choose f hl h₀ h₁ hr using fun e : Active E =>
    (D.rule e).recover H (A e.val.1) (hA _) (he _ _ e.property)
  choose K hK using hl
  exact ⟨A,f,Finset.univ.sup K,fun e => (hK e).weaken (Finset.le_sup (Finset.mem_univ e)),
    h₀,h₁,hr⟩

namespace Prescription

variable (P : Prescription D H)

theorem ends (he : EndsAt a (step e.val.2) p) (hx : ‖x-p‖ ≤ 1/4) :
    P.f e (x-a) = P.A e.val.1 (L (x-p)) - stretch H (L (x-p)) := by
  rcases he with rfl | rfl
  · exact P.left _ _ hx
  · rw [← sub_sub] at hx ⊢
    exact P.right _ _ hx

theorem vanishes (e : Active E) : P.f e 0 = 0 := by
  rw [P.left e 0 (by norm_num),map_zero,map_zero,stretch_zero,sub_zero]

theorem amplitude (hx : x ∈ D.part e) : ‖P.f e x‖ ≤ P.K * 2 := by
  have h := lipschitzWith_iff_norm_sub_le.mp (P.lip e) x 0
  rw [P.vanishes,sub_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (D.local_bound hx) P.K.coe_nonneg)

end Prescription
namespace Prescription

variable (P : Prescription D H)

def partValue (N : ℕ) (x v : X d) : Prop :=
  ∃ (e : Active E) (j : Fin N) (z : Fin d → ℤ),
    x - start N e.val.1 e.val.2 j.val z ∈ D.part e ∧
    v = P.f e (x - start N e.val.1 e.val.2 j.val z)

def values (N : ℕ) (x v : X d) : Prop :=
  (x ∉ zone d k N ∧ v = 0) ∨ P.partValue N x v

theorem part_shift (N : ℕ) : OnGrid N (P.partValue N) := by
  intro z x
  ext v
  constructor
  · rintro ⟨e,j,w,hx,hv⟩
    refine ⟨e,j,w-z,?_⟩
    have he : x - start N e.val.1 e.val.2 j.val (w-z) =
        x + periodVec N z - start N e.val.1 e.val.2 j.val w := by
      rw [start,periodVec_sub,← add_sub_assoc,sub_sub_eq_add_sub]
      rfl
    rw [he]
    exact ⟨hx,hv⟩
  · rintro ⟨e,j,w,hx,hv⟩
    refine ⟨e,j,w+z,?_⟩
    have he : x + periodVec N z - start N e.val.1 e.val.2 j.val (w+z) =
        x - start N e.val.1 e.val.2 j.val w := by
      rw [start,periodVec_add,← add_assoc,add_sub_add_right_eq_sub]
      rfl
    rw [he]
    exact ⟨hx,hv⟩

theorem values_shift (N : ℕ) : OnGrid N (P.values N) := by
  intro z x
  ext v
  simp only [values,P.part_shift N z x,show (x + periodVec N z ∈ zone d k N) =
    (x ∈ zone d k N) from zone_shift d k N z x]

theorem values_bound (hv : P.values N x v) : ‖v‖ ≤ P.K * 2 := by
  rcases hv with ⟨_,rfl⟩|⟨e,j,z,hx,rfl⟩
  · rw [norm_zero]; positivity
  · exact P.amplitude hx

theorem part_nearby (hv : P.partValue N x v) (hxy : dist x y ≤ 1/100) :
    y ∈ zone d k N := by
  obtain ⟨e,j,z,hx,_⟩ := hv
  let a := start N e.val.1 e.val.2 j.val z
  have h : dist x a ≤ 2 := by rw [dist_eq_norm]; exact D.local_bound hx
  simp only [zone,mem_iUnion,mem_ball]
  exact ⟨e.val.1,e.val.2,j,z,(dist_triangle y x a).trans_lt
    (by rw [dist_comm y]; linarith only [h,hxy])⟩

end Prescription
namespace Prescription

variable (P : Prescription D H)

theorem part_close (hg : GridSeparation d) (hk : d = 2 → k = 1) (hN : 4*k+4 ≤ N)
    (hv : P.partValue N x v) (hw : P.partValue N y w) (hxy : dist x y ≤ 1/100) :
    dist v w ≤ P.K * dist x y := by
  obtain ⟨e,j,z,hx,rfl⟩ := hv
  obtain ⟨e',j',z',hy,rfl⟩ := hw
  let a := start N e.val.1 e.val.2 j.val z
  let a' := start N e'.val.1 e'.val.2 j'.val z'
  have hx' : Along a (step e.val.2) x := (D.rule e).thin _ hx
  have hy' : Along a' (step e'.val.2) y := (D.rule e').thin _ hy
  have h := hg k N hk hN e.val.1 e'.val.1 e.val.2 e'.val.2 j j' z z' x y
    hx' hy' (by rwa [← dist_eq_norm])
  suffices he : P.f e' (y-a') = P.f e (y-a) by
    change dist (P.f e (x-a)) (P.f e' (y-a')) ≤ _
    rw [he,← dist_sub_right x y a]
    exact (P.lip e).dist_le_mul _ _
  obtain ⟨hh,⟨ha,hi⟩|⟨p,he,he',-,hp⟩⟩ := h
  · have ht : e = e' := Subtype.ext (Prod.ext hh hi)
    rw [show a = a' from ha,ht]
  · rw [P.ends he' hp,P.ends he hp,hh]

theorem values_close (hg : GridSeparation d) (hk : d = 2 → k = 1) (hN : 4*k+4 ≤ N)
    (hv : P.values N x v) (hw : P.values N y w) (hxy : dist x y ≤ 1/100) :
    dist v w ≤ P.K * dist x y := by
  rcases hv with ⟨hx,rfl⟩|hv <;> rcases hw with ⟨hy,rfl⟩|hw
  · rw [dist_self]; positivity
  · exact (hx (P.part_nearby hw (by rwa [dist_comm]))).elim
  · exact (hy (P.part_nearby hv hxy)).elim
  · exact P.part_close hg hk hN hv hw hxy

theorem consistent (hg : GridSeparation d) (hk : d = 2 → k = 1) (hN : 4*k+4 ≤ N) :
    Consistent (400 * P.K) (P.values N) := by
  intro x v hv y w hw
  push_cast
  by_cases hxy : dist x y ≤ 1/100
  · exact (P.values_close hg hk hN hv hw hxy).trans
      (mul_le_mul_of_nonneg_right (by linarith [P.K.coe_nonneg]) dist_nonneg)
  · rw [dist_eq_norm v w]
    refine (norm_sub_le _ _).trans ?_
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hxy) P.K.coe_nonneg
    linarith only [hm,P.values_bound hv,P.values_bound hw]

end Prescription
end Milton.P8.Rigid
