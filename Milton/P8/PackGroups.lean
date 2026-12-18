import Milton.P8.PackGrid

/-! Equal shares in a prescribed positive number of groups, in any positive dimension. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ}

attribute [local instance] period_probability

private theorem small_side (hd : 0 < d) (C V : ℝ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ C * (h^d / V) < η := by
  have hne : d ≠ 0 := hd.ne'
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
theorem pack_groups_pos (hd : 0 < d) (L : Lattice d)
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

theorem pack_open_pos (_hd : 0 < d) (L : Lattice d) (U : Set (X d))
    (ho : IsOpen U) (hu : U ⊆ openPeriod L) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (q : Fin n → Patch L), (∀ i, (q i).region ⊆ U) ∧
      Pairwise (fun i j => Disjoint (q i).region (q j).region) ∧
      (periodMeasure L).real U - ε < ∑ i, (q i).share := by
  obtain ⟨δ,hδ,hgrid⟩ := pack_fine L U ho hu he
  obtain ⟨n,q,_,huq,hdis,hcover⟩ := hgrid (δ/2) (half_pos hδ) (half_lt_self hδ)
  exact ⟨n,q,fun i => (image_mono (openCube_subset d)).trans (huq i),hdis,hcover⟩

end Milton.P8
