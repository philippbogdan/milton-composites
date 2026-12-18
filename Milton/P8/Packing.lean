import Milton.P8.PackGrid
import Milton.P8.Shrink

/-!
A finite packing may be rescaled to any strictly smaller total share.
The same grid provides arbitrarily many equal-volume copies in a fixed
number of groups by discarding fewer than one group of patches.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {L : Lattice d}

attribute [local instance] period_probability

theorem openPeriod_mass (L : Lattice d) : (periodMeasure L).real (openPeriod L) = 1 := by
  rw [periodMeasureReal_apply_of_subset Subset.rfl,
    div_self (measureReal_openPeriod_pos L).ne']

theorem shrink_to_total {ι : Type*} [Fintype ι] (hd : dimOK d)
    (q : ι → Patch L) (hq : Pairwise fun i j => Disjoint (q i).region (q j).region)
    {t : ℝ} (ht : 0 < t) (ht' : t < ∑ i, (q i).share) :
    ∃ q' : ι → Patch L, (∀ i, (q' i).place '' closedCube d ⊆ (q i).region) ∧
      Pairwise (fun i j => Disjoint (q' i).region (q' j).region) ∧
      ∑ i, (q' i).share = t := by
  have hd' : d ≠ 0 := by unfold dimOK at hd; omega
  let s := ∑ i, (q i).share
  have hc : Continuous (fun a : ℝ => a^d*s) := (continuous_id.pow d).mul continuous_const
  have ht0 : t ∈ Icc ((0 : ℝ)^d*s) ((1 : ℝ)^d*s) := by
    simpa [zero_pow hd', s] using (show 0 ≤ t ∧ t ≤ s from ⟨ht.le, ht'.le⟩)
  obtain ⟨a, ha, hval⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht0
  change a^d * s = t at hval
  have hpos : 0 < a := ha.1.lt_of_ne (by
    intro h
    rw [← h, zero_pow hd', zero_mul] at hval
    exact ht.ne hval)
  have hlt : a < 1 := ha.2.lt_of_ne (by
    intro h
    rw [h, one_pow, one_mul] at hval
    exact ht'.ne hval.symm)
  refine ⟨fun i => (q i).shrink a hpos ha.2,
    fun i => (q i).closed_shrink_subset a hpos ha.2 hlt,
    fun _ _ hij => Patch.shrink_disjoint a hpos ha.2 (hq hij), ?_⟩
  simp only [Patch.share_shrink, ← Finset.mul_sum]
  exact hval

/-- Prescribe the exact total share of the inserted cubes. -/
theorem pack_exact (hd : dimOK d) (L : Lattice d) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ (n : ℕ) (q : Fin n → Patch L), Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
      ∑ i, (q i).share = t := by
  obtain ⟨n,q,_,hq,hcov⟩ := pack_open hd L (openPeriod L)
    (isOpen_openPeriod L) Subset.rfl (sub_pos.mpr ht')
  rw [openPeriod_mass, sub_sub_cancel] at hcov
  obtain ⟨q',_,hq',htot⟩ := shrink_to_total hd q hq ht hcov
  exact ⟨n,q',hq',htot⟩

private theorem small_side (hd : dimOK d) (C V : ℝ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ C * (h^d / V) < η := by
  have hne : d ≠ 0 := by unfold dimOK at hd; omega
  have hc : Continuous (fun h : ℝ => C * (h^d / V)) :=
    continuous_const.mul ((continuous_id.pow d).div_const V)
  have ht := (hc.tendsto 0).eventually_lt_const
    (u := η) (by simpa [zero_pow hne] using hη)
  have ht' : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < δ ∧ C * (h^d / V) < η :=
    ((eventually_lt_nhds hδ).and ht).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h from self_mem_nhdsWithin).and ht').exists

private theorem discard_remainder {r n : ℕ} (hr : 0 < r) (N₀ : ℕ)
    {v η s : ℝ} (hη : η ≤ v/2) (hs : 0 < s)
    (hsmall : (r : ℝ) * (N₀ + 1 : ℝ) * s < η)
    (hcov : v - η < (n : ℝ) * s) :
    N₀ ≤ n / r ∧ v - 2 * η < (r : ℝ) * (n / r : ℕ) * s := by
  have hcount : (r : ℝ) * (N₀ + 1 : ℝ) < n :=
    (mul_lt_mul_iff_left₀ hs).mp (by linarith)
  have hcount' : r * (N₀+1) < n := by exact_mod_cast hcount
  have hrem : (n % r : ℕ) < r := Nat.mod_lt n hr
  have hrem' : (n % r : ℕ) * s < (r : ℝ) * s :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hrem) hs
  have heq : (r : ℝ) * (n/r : ℕ) + (n%r : ℕ) = n := by
    exact_mod_cast Nat.div_add_mod n r
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hmul : (r : ℝ) * s ≤ (r : ℝ) * (N₀ + 1 : ℝ) * s :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR.le
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) hs.le
  constructor
  · rw [Nat.le_div_iff_mul_le hr, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hcount'.le
  · have heq' := congrArg (· * s) heq
    linarith only [hrem',hmul,hsmall,hcov,heq']

/-- A finite number of equal shares in each of r groups. -/
theorem pack_groups (hd : dimOK d) (L : Lattice d)
    (K : Set (X d)) (ho : IsOpen K) (hk : K ⊆ openPeriod L)
    (hpos : 0 < (periodMeasure L).real K) {ε : ℝ} (he : 0 < ε)
    {r : ℕ} (hr : 0 < r) (N₀ : ℕ) :
    ∃ (N : ℕ) (q : Fin r × Fin N → Patch L) (s : ℝ), N₀ ≤ N ∧ 0 < s ∧
      (∀ i, (q i).share = s) ∧ Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
      (∀ i, (q i).region ⊆ K) ∧
      (periodMeasure L).real K - ε < (r : ℝ) * N * s ∧ (r : ℝ) * N * s ≤ 1 := by
  let η := min (ε/2) ((periodMeasure L).real K/2)
  have hη : 0 < η := lt_min (half_pos he) (half_pos hpos)
  obtain ⟨δ,hδ,hpack⟩ := pack_fine L K ho hk hη
  obtain ⟨h,hh,hs,hsmall⟩ :=
    small_side hd ((r : ℝ) * (N₀ + 1 : ℝ)) (volume.real (openPeriod L)) hη hδ
  obtain ⟨n,q,hside,hsub,hdis,hcov⟩ := hpack h hh hs
  let s := h^d / volume.real (openPeriod L)
  have hs' : 0 < s := div_pos (pow_pos hh d) (measureReal_openPeriod_pos L)
  have hq (i) : (q i).share = s := by rw [Patch.share_eq, hside]
  simp only [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcov
  obtain ⟨hN, ht⟩ := discard_remainder hr N₀ (min_le_right _ _) hs' hsmall hcov
  have hle : Fintype.card (Fin r × Fin (n/r)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  have hdis' : Pairwise fun i j => Disjoint (q (f i)).region (q (f j)).region :=
    fun _ _ hij => hdis (f.injective.ne hij)
  refine ⟨n/r,q ∘ f,s,hN,hs',fun i => hq (f i),hdis',
    fun i => (image_mono (openCube_subset d)).trans (hsub (f i)),?_,?_⟩
  · have hη' : η ≤ ε/2 := min_le_left _ _
    linarith
  · have hu := share_sum_le_one (q ∘ f) hdis'
    simpa [Function.comp_def, hq, nsmul_eq_mul] using hu

/-- A finite number of equal shares in each of r groups. -/
theorem pack_period (hd : dimOK d) (L : Lattice d) {ε : ℝ} (he : 0 < ε)
    {r : ℕ} (hr : 0 < r) (N₀ : ℕ) :
    ∃ (N : ℕ) (q : Fin r × Fin N → Patch L) (s : ℝ), N₀ ≤ N ∧ 0 < s ∧
      (∀ i, (q i).share = s) ∧ Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
      1 - ε < (r : ℝ) * N * s ∧ (r : ℝ) * N * s ≤ 1 := by
  obtain ⟨N,q,s,hN,hs,hq,hdis,_,hcov,hbound⟩ :=
    pack_groups hd L (openPeriod L) (isOpen_openPeriod L) Subset.rfl
      (by rw [openPeriod_mass]; exact one_pos) he hr N₀
  rw [openPeriod_mass] at hcov
  exact ⟨N,q,s,hN,hs,hq,hdis,hcov,hbound⟩

end Milton.P8
