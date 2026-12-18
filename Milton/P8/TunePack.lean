import Milton.P8.Weights
import Milton.P8.Packing
import Milton.P8.PackGroups

/-! A continuous family of packings. On each opposite pair of parameter
faces the corresponding signed share is respectively below −1/(2r)
and above 1/(2r), with r the number of parameters. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic Set
variable {d N : ℕ} {L : Lattice d} {K : Set (X d)}
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

def bias (q : J → Patch L) (group : J → ι) (plus : J → Bool) (i : ι) : ℝ :=
  ∑ j, (q j).share * (if i = group j then sign (plus j) else 0)

structure Layout (ι J : Type) [Fintype ι] [DecidableEq ι] [Fintype J]
    (L : Lattice d) (K : Set (X d)) (ρ : ℝ) where
  q : (ι → ℝ) → J → Patch L
  group : J → ι
  plus : J → Bool
  base : ∀ j, Continuous (fun x => (q x j).base)
  side : ∀ j, Continuous (fun x => (q x j).side)
  inside : ∀ x j, (q x j).region ⊆ K
  disjoint : ∀ x, Pairwise (fun i j => Disjoint (q x i).region (q x j).region)
  large : ∀ x, 1 - ρ < ∑ j, (q x j).share
  neg : ∀ x i, x i = -1 → (Fintype.card ι : ℝ) * bias (q x) group plus i < -1/2
  pos : ∀ x i, x i = 1 → 1/2 < (Fintype.card ι : ℝ) * bias (q x) group plus i

variable {s η v ρ : ℝ}

omit [DecidableEq ι] in
private theorem large_total (hη : 0 < η) (hu : η ≤ 1/2) (hv : v ≤ 1/8)
    (hρ : 3*v < ρ) (hw : 1-v < (1-η)^d) (hs : 0 < s)
    (hss : (Fintype.card ι : ℝ) * s < v)
    (hpack : 1 - v < (Fintype.card ι : ℝ) * (N : ℝ) * s)
    (q : (ι × Fin N) × Bool → Patch L) (x : ι → ℝ)
    (hq : ∀ j, (q j).share = s * length (slider η j.1.2 (x j.1.1)) j.2 ^ d) :
    1 - ρ < ∑ j, (q j).share := by
  have hc (i : ι) : s * ((N:ℝ) - 1) * (1-η)^d ≤
      ∑ k : Fin N, ∑ b : Bool, (q ((i,k),b)).share := by
    simp only [Fintype.sum_bool,hq,length,ite_true,Bool.false_eq_true,ite_false]
    have h := mul_le_mul_of_nonneg_left (coverage d N hη hu (x i)) hs.le
    unfold covered at h
    rw [mul_add,Finset.mul_sum] at h
    simp only [mul_add,add_comm (s * (1 - _) ^ d)] at h
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply lt_of_lt_of_le _ hsum
  have he : 1-2*v < (Fintype.card ι : ℝ) * (s * (N - 1 : ℝ)) := by
    linarith only [hss,hpack]
  have hb := mul_lt_mul_of_pos_right he (show 0 < (1-η)^d by linarith)
  have hu' := mul_lt_mul_of_pos_left hw (show 0 < 1-2*v by linarith)
  linarith only [hb,hu',sq_nonneg v,hρ]

private theorem bias_eq (q : (ι × Fin N) × Bool → Patch L) (x : ι → ℝ)
    (hq : ∀ j, (q j).share = s * length (slider η j.1.2 (x j.1.1)) j.2 ^ d)
    (i : ι) (u : ℝ) (he : ∀ k : Fin N, slider η k (x i) = u) :
    bias q (fun j => j.1.1) Prod.snd i = N * s * (u^d - (1-u)^d) := by
  unfold bias
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [hq,he,length,sign,nsmul_eq_mul]
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem face_estimate {a : ℝ} (hv : v ≤ 1/8) (hw : 1-v < (1-η)^d)
    (hw' : η^d < v) (hpack : 1-v < a) :
    1/2 < a * ((1-η)^d - η^d) := by
  have h : 1-2*v < (1-η)^d - η^d := by linarith
  have hp := mul_lt_mul_of_pos_left h (show 0 < a by linarith)
  have ht := mul_lt_mul_of_pos_right hpack (show 0 < 1-2*v by linarith)
  linarith only [hp,ht,hv,sq_nonneg v]

theorem pack_layout_pos (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : 0 < d) (L : Lattice d) (K : Set (X d)) (ho : IsOpen K)
    (hk : K ⊆ openPeriod L) (hρ : 0 < ρ)
    (hm : 1 - min (ρ/8) (1/16) ≤ (periodMeasure L).real K) :
    ∃ N : ℕ, Nonempty (Layout ι ((ι × Fin N) × Bool) L K ρ) := by
  let v := min (ρ/4) (1/8)
  have hv : 0 < v := lt_min (by positivity) (by norm_num)
  have hv1 : v ≤ 1/8 := min_le_right _ _
  have hv2 : 3*v < ρ := by
    have : v ≤ ρ/4 := min_le_left _ _
    linarith
  have hm' : 1 - v/2 ≤ (periodMeasure L).real K := by
    apply le_trans _ hm
    unfold v
    simp only [min_def]
    split_ifs <;> linarith
  have hd' : 0 < d := hd
  obtain ⟨η,hη,hu,hw,hw'⟩ := choose_width hd' hv
  have hr : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (1/v)
  obtain ⟨N,q,s,hN,hs,hq,hdq,hiq,hpack,hmax⟩ :=
    pack_groups_pos hd L K ho hk (by linarith) (half_pos hv) hr N₀
  have hpack' : 1 - v < (Fintype.card ι : ℝ) * N * s := by linarith
  have hss : (Fintype.card ι : ℝ) * s < v := by
    have ha : (1:ℝ) < N * v :=
      (div_lt_iff₀ hv).mp (hN₀.trans_le (Nat.cast_le.mpr hN))
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    linarith only [ha,hmax]
  let e := Equiv.prodCongr (Fintype.equivFin ι) (Equiv.refl (Fin N))
  let p := q ∘ e
  let z (x : ι → ℝ) (w : ι × Fin N) := slider η w.2 (x w.1)
  have hz (x w) : 0 < z x w := slider_pos hη _ _
  have hz' (x w) : z x w < 1 := slider_lt hη hu _ _
  have hzc (w : ι × Fin N) : Continuous (fun x => z x w) :=
    (continuous_slider _ _).comp (continuous_apply w.1)
  let r (x : ι → ℝ) (j : (ι × Fin N) × Bool) :=
    (p j.1).corner (hz x j.1) (hz' x j.1) j.2
  have hshare (x j) : (r x j).share =
      s * length (slider η j.1.2 (x j.1.1)) j.2 ^ d := by
    dsimp only [r]
    rw [Patch.share_corner]
    exact congrArg (· * length (z x j.1) j.2 ^ d) (hq (e j.1))
  have hb := face_estimate hv1 hw hw' hpack'
  refine ⟨N,⟨r,fun j => j.1.1,Prod.snd,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    apply (p j.1).continuous_place.comp
    apply continuous_pi
    intro i
    cases hj : j.2 <;> simp only [anchor,Bool.false_eq_true,ite_false,ite_true]
    · exact continuous_const
    · exact continuous_const.sub (hzc j.1)
  · intro j
    change Continuous (fun x => (p j.1).side * length (z x j.1) j.2)
    apply continuous_const.mul
    cases j.2
    · exact continuous_const.sub (hzc j.1)
    · exact hzc j.1
  · intro x j
    exact ((p j.1).corner_region_subset _ _ _).trans (hiq _)
  · intro x
    exact Patch.pairwise_corner hd' p (fun _ _ he => hdq (e.injective.ne he)) (hz x) (hz' x)
  · intro x
    exact large_total hη hu hv1 hv2 hw hs hss hpack' _ _ (hshare x)
  · intro x i hi
    rw [bias_eq _ _ (hshare x) i η (fun k => by rw [hi,slider_neg_one hη])]
    linarith only [hb]
  · intro x i hi
    rw [bias_eq _ _ (hshare x) i (1-η) (fun k => by rw [hi,slider_one hη hu]),
      sub_sub_cancel]
    linarith only [hb]

theorem pack_layout (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : dimOK d) (L : Lattice d) (K : Set (X d)) (ho : IsOpen K)
    (hk : K ⊆ openPeriod L) (hρ : 0 < ρ)
    (hm : 1 - min (ρ/8) (1/16) ≤ (periodMeasure L).real K) :
    ∃ N : ℕ, Nonempty (Layout ι ((ι × Fin N) × Bool) L K ρ) :=
  pack_layout_pos ι (by unfold dimOK at hd; omega) L K ho hk hρ hm

end Milton.P8.Tune
