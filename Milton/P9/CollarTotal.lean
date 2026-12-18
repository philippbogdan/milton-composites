import Milton.P9.Packets
import Milton.P9.BlockForce

/-!
Force and torque on a pair of collars and then on an entire face.
Only the skew part of the first moment is prescribed. The averaged
point is on the virtual face.
-/
noncomputable section
namespace Milton.P9.Pair
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {C : ℝ} {K : Set (X d)} {o o' p v u : X d} {g g' : X d → X d}

theorem packet_integrable (hg : Packet K C o v g) : Integrable g :=
  hg.smooth.continuous.integrable_of_hasCompactSupport hg.compact

theorem packet_moment (hg : Packet K C o v g) (j k : Fin d) :
    Integrable (fun x => x j * g x k) :=
  ((continuous_apply j).mul ((continuous_apply k).comp hg.smooth.continuous)
    ).integrable_of_hasCompactSupport (hg.compact.comp_left (g := fun y : X d => y k) rfl).mul_left

theorem pair_packet (hg : Packet K C o v g) (hg' : Packet K C o' v g')
    (ho : o + o' = (2:ℝ) • p) (hv : (2:ℝ) • v = u) : Packet K (2*C) p u (g+g') := by
  subst u
  refine ⟨hg.smooth.add hg'.smooth,hg.compact.add hg'.compact,
    (tsupport_add _ _).trans (union_subset hg.inside hg'.inside),?_,?_,?_⟩
  · intro x
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hg.bound x) (hg'.bound x))
  · simp only [Pi.add_apply]
    rw [integral_add (packet_integrable hg) (packet_integrable hg'),hg.force,hg'.force,two_smul]
  · intro j k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
    rw [integral_add (packet_moment hg j k) (packet_moment hg' j k),
      integral_add (packet_moment hg k j) (packet_moment hg' k j),add_sub_add_comm,
      hg.couple,hg'.couple]
    have he (l) : o l + o' l = 2 * p l := congrFun ho l
    rw [sub_add_sub_comm,← add_mul,← add_mul,he,he]
    ring

theorem center_total (M : ℕ) (i j : Fin d) :
    (∑ k : FaceTile M i, tileCenter i k M j) = (M:ℝ)^(d-1) * facePoint M i j := by
  rw [Central.center_sum]
  by_cases hj : j = i <;> simp [Central.faceMoment,facePoint,hj]
  ring

theorem face_packet_sum (i : Fin d) (f : FaceTile M i → X d → X d)
    (h : ∀ k, Packet K C (tileCenter i k M) v (f k)) :
    Packet K ((M:ℝ)^(d-1)*C) (facePoint M i) ((M:ℝ)^(d-1) • v)
      (fun x => ∑ k, f k x) := by
  have hc : IsCompact (⋃ k, tsupport (f k)) := isCompact_iUnion fun k => (h k).compact
  have hs : tsupport (fun x => ∑ k, f k x) ⊆ ⋃ k, tsupport (f k) := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    apply hx
    exact Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport
      (fun ht => hn (mem_iUnion.mpr ⟨k,ht⟩))
  refine ⟨ContDiff.sum fun k _ => (h k).smooth,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (iUnion_subset fun k => (h k).inside),?_,?_,?_⟩
  · intro x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (h k).bound x).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Central.tile_count,nsmul_eq_mul,Nat.cast_pow]
  · rw [integral_finsetSum _ (fun k _ => packet_integrable (h k))]
    simp only [fun k => (h k).force,Finset.sum_const,Finset.card_univ,Central.tile_count,
      ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow]
  · intro j l
    simp only [Finset.sum_apply,Finset.mul_sum]
    rw [integral_finsetSum _ (fun k _ => packet_moment (h k) j l),
      integral_finsetSum _ (fun k _ => packet_moment (h k) l j),← Finset.sum_sub_distrib]
    simp_rw [fun k => (h k).couple]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,center_total,center_total]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

end Milton.P9.Pair
