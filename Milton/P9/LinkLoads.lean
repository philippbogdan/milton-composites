import Milton.P9.LinkGeometry
import Milton.P9.BlockForce

/-!
Each low face contributes exactly M^(d-1) copies of its matrix
column, independently of the skew or sign of the load profiles.
Multiplication by the period displacement gives the total flux.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic Milton.P8 MeasureTheory Set

variable {d M : ℕ} {w B : ℝ} {L : Lattice d} {x : X d} {P Q : FacePressure d M}

theorem face_support (S : V d) (P : FacePressure d M) (i : Fin d) :
    tsupport (faceLoad S P i) ⊆ ⋃ k, tsupport (P i k) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun ht => hn (mem_iUnion.mpr ⟨k,ht⟩)),zero_smul]

theorem negative_support (S : V d) (P : FacePressure d M) :
    tsupport (fun x => -total S P x) ⊆ ⋃ i, tsupport (faceLoad S P i) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  exact neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ =>
    image_eq_zero_of_notMem_tsupport (fun ht => hn (mem_iUnion.mpr ⟨i,ht⟩)))

theorem common_inside (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hp : ∀ i k, TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M B (P i k)) (T : V d) :
    tsupport (fun x => -total T P x) ⊆ openPeriod L ∩ shifted L (baseShift d w) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (negative_support T P hx)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (face_support T P i hi)
  exact slot_high h hL ((hp i k).inside hk)

theorem moving_inside (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hq : ∀ i k, TileLoad i k (3*w) (6*w) 0 B (Q i k)) (S : V d)
    (i : Fin d) (hx : x ∈ tsupport (faceLoad S Q i)) :
    x ∈ openPeriod L ∧ x + periodStep L i ∈ shifted L (baseShift d w) := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (face_support S Q i hx)
  exact slot_low h hL ((hq i k).inside hk)

theorem face_mass (h : Size M w) (hq : Ready w B false Q) (S : V d) (i j : Fin d) :
    (∫ x, faceLoad S Q i x j) = (M:ℝ)^(d-1) * S.val (j,i) := by
  have hi (k : FaceTile M i) : Integrable (fun x => Q i k x * S.val (j,i)) :=
    ((hq i k).smooth.continuous.integrable_of_hasCompactSupport ((hq i k).compact h)).mul_const _
  simp only [faceLoad,Finset.sum_apply,Pi.smul_apply,column,smul_eq_mul]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp [integral_mul_const,fun k => (hq i k).mass]

theorem link_flux (hd : 3 ≤ d) (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hv : volume.real (openPeriod L) = (M:ℝ)^d) (hq : Ready w B false Q)
    (S : V d) (j k : Fin d) :
    ∑ i, periodStep L i k * (∫ x, faceLoad S Q i x j) =
      volume.real (openPeriod L) * S.val (j,k) := by
  rw [hv,Finset.sum_eq_single k]
  · rw [period_step hL,face_mass h hq]
    simp only [step,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,← mul_assoc,
      ← pow_succ',Nat.sub_add_cancel (show 1 ≤ d by omega)]
  · intro i _ hi
    rw [period_step hL]
    simp [step,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem demand_eq (hL : ∀ x, L x = (M:ℝ) • x) (S T : V d) (P Q : FacePressure d M)
    (x : X d) :
    demand S T P Q x = -(-total T P x) - ∑ i, faceLoad S Q i (x - periodStep L i) := by
  simp only [demand,Finset.sum_sub_distrib,neg_neg,period_step hL]
  rfl

end Milton.P9.Central
