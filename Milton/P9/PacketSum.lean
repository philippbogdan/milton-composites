import Milton.P9.Packets

/-!
# Combining balanced loads at a virtual point

For a face collar all loads can be referred to its virtual centroid.
At the common hub these centroids are different. There the couple
cancels by symmetry of the perturbation matrix and the zero sum of
its columns.
-/

noncomputable section
namespace Milton.P9.Packet
open Milton.Elastic Set MeasureTheory
open scoped ContDiff
variable {d : ℕ} {K : Set (X d)} {C D : ℝ} {o u v : X d} {f g : X d → X d}

theorem mono (h : Packet K C o u f) (he : C ≤ D) : Packet K D o u f :=
  ⟨h.smooth,h.compact,h.inside,fun x => (h.bound x).trans he,h.force,h.couple⟩

theorem balance (h : Packet K C o u f) (hu : u = 0) : Packet K C 0 0 f := by
  subst u
  refine ⟨h.smooth,h.compact,h.inside,h.bound,h.force,fun j k => ?_⟩
  simp [h.couple]

theorem integrable (h : Packet K C o u f) : Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem moment (h : Packet K C o u f) (j k : Fin d) :
    Integrable (fun x => x j * f x k) :=
  ((continuous_apply j).mul ((continuous_apply k).comp h.smooth.continuous)
    ).integrable_of_hasCompactSupport
      (h.compact.comp_left (g := fun y : X d => y k) rfl).mul_left

theorem add (h : Packet K C o u f) (h' : Packet K D o v g) :
    Packet K (C + D) o (u+v) (fun x => f x + g x) := by
  refine ⟨h.smooth.add h'.smooth,h.compact.add h'.compact,
    (tsupport_add _ _).trans (union_subset h.inside h'.inside),
    fun x => (norm_add_le _ _).trans (add_le_add (h.bound x) (h'.bound x)),?_,?_⟩
  · rw [integral_add h.integrable h'.integrable,h.force,h'.force]
  · intro j k
    simp only [Pi.add_apply,mul_add]
    rw [integral_add (h.moment j k) (h'.moment j k),
      integral_add (h.moment k j) (h'.moment k j),add_sub_add_comm,h.couple,h'.couple]
    ring

theorem scale (h : Packet K C o u f) (a : ℝ) :
    Packet K (|a| * C) o (a • u) (fun x => a • f x) := by
  have ht : tsupport (fun x => a • f x) ⊆ tsupport f := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [he])
  refine ⟨h.smooth.const_smul _,(show IsCompact (tsupport f) from h.compact).of_isClosed_subset
    (isClosed_tsupport _) ht,ht.trans h.inside,?_,?_,?_⟩
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · rw [integral_smul,h.force]
  · intro j k
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,integral_const_mul]
    rw [← mul_sub,h.couple]
    ring

theorem hub_moment {T : V d} (ht : (∑ i, column T i) = 0) (M : ℕ) (j k : Fin d) :
    (∑ i, facePoint M i j * column T i k) = (M:ℝ)/2 * T.val (k,j) := by
  have hs : (∑ i, column T i k) = 0 := by
    rw [← Finset.sum_apply,ht]
    rfl
  simp only [facePoint,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hs,mul_zero,zero_add]
  simp [column]

theorem hub {M : ℕ} {T : V d} {G : Fin d → X d → X d}
    (ht : (∑ i, column T i) = 0)
    (h : ∀ i, Packet K C (facePoint M i) (column T i) (G i)) :
    Packet K ((d:ℝ)*C) 0 0 (fun x => ∑ i, G i x) := by
  have hs : tsupport (fun x => ∑ i, G i x) ⊆ ⋃ i, tsupport (G i) := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
    intro x hx
    by_contra he
    exact hx (Finset.sum_eq_zero fun j _ =>
      image_eq_zero_of_notMem_tsupport (fun hj => he (mem_iUnion.mpr ⟨j,hj⟩)))
  have hc : IsCompact (⋃ i, tsupport (G i)) := isCompact_iUnion fun i => (h i).compact
  refine ⟨ContDiff.sum fun i _ => (h i).smooth,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (iUnion_subset fun i => (h i).inside),?_,?_,?_⟩
  · intro x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (h i).bound x).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
    exact (Finset.sum_congr rfl fun i _ => (h i).force).trans ht
  · intro j k
    simp only [Finset.sum_apply,Finset.mul_sum,Pi.zero_apply,mul_zero,sub_zero]
    rw [integral_finsetSum _ (fun i _ => (h i).moment j k),
      integral_finsetSum _ (fun i _ => (h i).moment k j),← Finset.sum_sub_distrib]
    simp_rw [fun i => (h i).couple]
    rw [Finset.sum_sub_distrib,hub_moment ht,hub_moment ht,T.property j k,sub_self]

end Milton.P9.Packet
