import Milton.P9.BlockRim

/-!
For a symmetric matrix with zero sum of columns, the high-face
loads have zero total force and torque. Pairing each tile with the
reversed indices determines the total first moment without making
any regularity or positivity assumptions on the signs of the loads.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic Set MeasureTheory
open scoped ContDiff

variable {d M : ℕ} {w B : ℝ} {P : FacePressure d M} {s : Bool}

def total (S : V d) (P : FacePressure d M) (x : X d) : X d :=
  ∑ i, faceLoad S P i x

def Ready (w B : ℝ) (s : Bool) (P : FacePressure d M) : Prop :=
  ∀ i k, Pressure w B s i k (P i k)

theorem tile_count (M : ℕ) (i : Fin d) : Fintype.card (FaceTile M i) = M^(d-1) := by
  have h : Fintype.card {j : Fin d // j ≠ i} = d-1 := by
    simp
  unfold FaceTile
  rw [Fintype.card_fun,Fintype.card_fin,h]

def reflectTile (M : ℕ) (i : Fin d) : Equiv.Perm (FaceTile M i) where
  toFun k j := Fin.rev (k j)
  invFun k j := Fin.rev (k j)
  left_inv k := funext fun j => Fin.rev_rev (k j)
  right_inv k := funext fun j => Fin.rev_rev (k j)

theorem center_pair (i : Fin d) (k : FaceTile M i) (j : Fin d) :
    tileCenter i k M j + tileCenter i (reflectTile M i k) M j =
      (M:ℝ) + if j = i then (M:ℝ) else 0 := by
  by_cases he : j = i
  · simp [he,tileCenter]
  let a := k ⟨j,he⟩
  have hj : a.val + (Fin.rev a).val + 1 = M := by
    have := a.isLt
    rw [Fin.val_rev]
    omega
  have h : (a.val:ℝ) + ((Fin.rev a).val:ℝ) + 1 = M := by exact_mod_cast hj
  simp only [tileCenter,dite_eq_right he,ite_eq_right he,add_zero]
  change (a.val:ℝ) + 1/2 + (((Fin.rev a).val:ℝ) + 1/2) = M
  linarith

def faceMoment (d M : ℕ) : ℝ := ((M^(d-1) : ℕ):ℝ)*(M:ℝ)/2

theorem center_sum (M : ℕ) (i j : Fin d) :
    (∑ k : FaceTile M i, tileCenter i k M j) =
      faceMoment d M + if j = i then faceMoment d M else 0 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    (f := fun k : FaceTile M i => tileCenter i k M j + tileCenter i (reflectTile M i k) M j)
    (g := fun _ => (M:ℝ) + if j = i then (M:ℝ) else 0)
    rfl (fun k _ => center_pair i k j)
  rw [Finset.sum_add_distrib,Equiv.sum_comp (reflectTile M i) (fun k : FaceTile M i => tileCenter i k M j),
    Finset.sum_const,Finset.card_univ,tile_count,nsmul_eq_mul] at h
  unfold faceMoment
  by_cases he : j = i <;> simp only [he,ite_true,ite_false] at h ⊢ <;> linarith

theorem Ready.smooth (hp : Ready w B s P) (S : V d) : ContDiff ℝ ∞ (total S P) :=
  ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
    (hp i k).smooth.smul contDiff_const

theorem Ready.support (hp : Ready w B true P) (S : V d) : tsupport (total S P) ⊆ pad d M w := by
  apply closure_minimal _ (pad_compact d M w).isClosed
  intro x hx
  by_contra hn
  apply hx
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hn (spot_pad ((hp i k).inside ht))),
      zero_smul]

theorem Ready.bound (hp : Ready w B s P) (S : V d) (x : X d) :
    ‖total S P x‖ ≤ ∑ i, ∑ _k : FaceTile M i, B*‖column S i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hp i k).bound x) (norm_nonneg _)

theorem Ready.weighted (h : Size M w) (hp : Ready w B s P) (S : V d)
    {g : X d → ℝ} (hg : Continuous g) (j : Fin d) :
    (∫ x, g x * total S P x j) =
      ∑ i, (∑ k, ∫ x, g x * P i k x) * S.val (j,i) := by
  have hi (i : Fin d) (k : FaceTile M i) :
      Integrable (fun x => g x * P i k x * S.val (j,i)) :=
    ((hg.mul (hp i k).smooth.continuous).integrable_of_hasCompactSupport
      ((hp i k).compact h).mul_left).mul_const _
  simp only [total,faceLoad,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    column,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun k _ => hi i k),Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _

theorem sum_column (D : V d) (hD : (∑ i, column D i) = 0) (j : Fin d) :
    (∑ i, D.val (j,i)) = 0 := by
  simpa only [Finset.sum_apply,column,Pi.zero_apply] using congrFun hD j

theorem Ready.force (h : Size M w) (hp : Ready w B true P)
    (D : V d) (hD : (∑ i, column D i) = 0) :
    (∫ x, total D P x) = 0 := by
  have hc : HasCompactSupport (total D P) :=
    (pad_compact d M w).of_isClosed_subset (isClosed_tsupport _) (hp.support D)
  have hi := (hp.smooth D).continuous.integrable_of_hasCompactSupport (μ := volume) hc
  ext j
  have he := hp.weighted h D (g := fun _ => 1) continuous_const j
  simp only [one_mul,fun i k => (hp i k).mass,Finset.sum_const,Finset.card_univ,tile_count,
    nsmul_eq_mul,mul_one,← Finset.mul_sum,sum_column D hD,mul_zero] at he
  let L : X d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (L.integral_comp_comm hi).symm.trans he

theorem Ready.moment (h : Size M w) (hp : Ready w B true P)
    (D : V d) (hD : (∑ i, column D i) = 0) (j l : Fin d) :
    (∫ x, x j * total D P x l) = faceMoment d M * D.val (l,j) := by
  rw [hp.weighted h D (continuous_apply j) l]
  simp only [fun i k => (hp i k).first j,plane,ite_true,center_sum,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,sum_column D hD,mul_zero,zero_add]
  simp

theorem Ready.torque (h : Size M w) (hp : Ready w B true P)
    (D : V d) (hD : (∑ i, column D i) = 0) (j l : Fin d) :
    (∫ x, x j * total D P x l) = (∫ x, x l * total D P x j) := by
  rw [hp.moment h D hD j l,hp.moment h D hD l j,D.property j l]

end Milton.P9.Central
