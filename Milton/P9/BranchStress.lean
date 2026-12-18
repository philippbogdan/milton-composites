import Milton.P9.BranchArea
import Milton.P9.BranchMap

/-! Equilibrium at finite depth and geometric control of the L² tail. -/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {σ τ : Field d}

def stressRatio (d : ℕ) : ℝ := (2:ℝ)^(d-1) * gain d ^ 2 * radius d ^ d

theorem stress_ratio (hd : 2 ≤ d) : 0 ≤ stressRatio d ∧ stressRatio d ≤ 3/4 := by
  rcases (by omega : d = 2 ∨ d = 3 ∨ 3 < d) with rfl|rfl|h
  · norm_num [stressRatio,gain,radius]
  · norm_num [stressRatio,gain,radius]
  have he : stressRatio d = (weight d)⁻¹ ^ 2 * weight d * radius d := by
    have hp : radius d ^ d = radius d ^ (d-1) * radius d := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [stressRatio,hp]
    unfold weight gain
    ring
  rw [he,weight_large h]
  constructor <;> linarith only [radius_pos d,radius_half d]

theorem replicas_diff (i : Fin d) (h : LocalCorrection σ) (g : LocalCorrection τ) :
    (∫ x, ‖replicas i σ x - replicas i τ x‖ ^ 2) =
      stressRatio d * (∫ x, ‖σ x - τ x‖ ^ 2) := by
  classical
  let f (a : Child i) (x : X d) := ‖copy a σ x - copy a τ x‖ ^ 2
  have he (x : X d) : ‖replicas i σ x - replicas i τ x‖ ^ 2 = ∑ a : Child i, f a x := by
    by_cases hx : ∃ a : Child i, x ∈ box a
    · obtain ⟨a,ha⟩ := hx
      rw [replicas_at a h ha,replicas_at a g ha,Finset.sum_eq_single a]
      · intro b _ hb
        have hu := disjoint_left.mp (disjoint_box hb.symm) ha
        simp [f,copy_off b h hu,copy_off b g hu]
      · simp
    push Not at hx
    simp [replicas_off h hx,replicas_off g hx,f,fun a => copy_off a h (hx a),
      fun a => copy_off a g (hx a)]
  have hc (a : Child i) :
      (∫ x, f a x) = gain d ^ 2 * (radius d ^ d * (∫ x, ‖σ x - τ x‖ ^ 2)) := by
    simp only [f,copy,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (gain_pos d),mul_pow]
    rw [integral_const_mul]
    rw [integral_get a (fun x => ‖σ x - τ x‖ ^ 2),smul_eq_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_diff_cost (copy_correct a h) (copy_correct a g))]
  change (∑ a, ∫ x, f a x) = _
  simp only [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,child_count,Nat.cast_pow,
    Nat.cast_ofNat,stressRatio]
  ring

theorem replicas_cost (i : Fin d) (h : LocalCorrection σ) :
    (∫ x, ‖replicas i σ x‖ ^ 2) = stressRatio d * (∫ x, ‖σ x‖ ^ 2) := by
  have h0 : replicas i 0 = 0 := by
    funext x
    simp [replicas,Finset.sum_apply,copy]
  simpa only [h0,Pi.zero_apply,sub_zero] using replicas_diff i h correction_zero

private theorem two_cost (h : LocalCorrection σ) (g : LocalCorrection τ) :
    (∫ x, ‖σ x + τ x‖ ^ 2) ≤ 5 * (∫ x, ‖σ x‖ ^ 2) + 5/4 * (∫ x, ‖τ x‖ ^ 2) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((integrable_cost h).const_mul _) ((integrable_cost g).const_mul _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (((integrable_cost h).const_mul _).add ((integrable_cost g).const_mul _))
  filter_upwards with x
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (σ x) (τ x)) 2).trans
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (4 * ‖σ x‖ - ‖τ x‖)]

variable {S : ℕ → Set (X d)} {C : ℝ} {p : ℝ → ℝ} {s : ℕ → Field d}

def total (i : Fin d) (s : ℕ → Field d) (n : ℕ) : ℕ → Field d
  | 0 => 0
  | k+1 => s n + replicas i (total i s (n+1) k)

theorem total_correct (i : Fin d) (h : ∀ n, LocalCorrection (s n)) (n k : ℕ) :
    LocalCorrection (total i s n k) := by
  induction k generalizing n with
  | zero => exact correction_zero
  | succ k ih => exact correction_add (h _) (replicas_correct i (ih _))

theorem total_bound (hd : 2 ≤ d) (hC : 0 < C)
    (h : ∀ n, Node i p (generation n) C (S n) (s n)) (n k : ℕ) :
    (∫ x, ‖total i s n k x‖ ^ 2) ≤ 80 * C := by
  induction k generalizing n with
  | zero => simpa [total] using (show 0 ≤ 80 * C by positivity)
  | succ k ih =>
    have hc := total_correct i (fun j => (h j).correct) (n+1) k
    apply (two_cost (h n).correct (replicas_correct i hc)).trans
    rw [replicas_cost i hc]
    have hq := mul_le_mul (stress_ratio hd).2 (ih (n+1))
      (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
    linarith only [(h n).bound,hq]

theorem total_diff (hd : 2 ≤ d) (hC : 0 < C)
    (h : ∀ n, Node i p (generation n) C (S n) (s n)) (n k j : ℕ) :
    (∫ x, ‖total i s n (k+j) x - total i s n k x‖ ^ 2) ≤ (3/4:ℝ)^k * (80 * C) := by
  induction k generalizing n with
  | zero =>
    simpa only [zero_add,total,Pi.zero_apply,sub_zero,pow_zero,one_mul] using
      total_bound hd hC h n j
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [total,Pi.add_apply,add_sub_add_left_eq_sub]
    rw [replicas_diff i (total_correct i (fun m => (h m).correct) (n+1) (k+j))
      (total_correct i (fun m => (h m).correct) (n+1) k),pow_succ',mul_assoc]
    exact mul_le_mul (stress_ratio hd).2 (ih (n+1)) (integral_nonneg fun _ => sq_nonneg _)
      (by norm_num)

theorem total_cauchy (hd : 2 ≤ d) (hC : 0 < C) (h : ∀ n, Node i p (generation n) C (S n) (s n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖total i s 0 n x - total i s 0 m x‖ ^ 2) ≤ ε := by
  have ht : Tendsto (fun k : ℕ => (3/4:ℝ)^k * (80 * C)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_const (80*C)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
  refine ⟨N,fun n hn m hm => ?_⟩
  rcases le_total n m with hnm|hmn
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnm
    simp_rw [norm_sub_rev (total i s 0 n _) (total i s 0 (n+j) _)]
    exact (total_diff hd hC h 0 n j).trans (hN n hn).le
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (total_diff hd hC h 0 m j).trans (hN m hm).le

theorem total_vanish (h : ∀ n, Node i p (generation n) C (S n) (s n)) {n k : ℕ} {x : X d}
    (hx : x ∈ barBox d \ cover i S n k) : background i p x + total i s n k x = 0 := by
  induction k generalizing n x with
  | zero => exact (hx.2 hx.1).elim
  | succ k ih =>
    have hc := total_correct i (fun j => (h j).correct) (n+1) k
    rw [total,Pi.add_apply,← add_assoc]
    by_cases ha : ∃ a : Child i, x ∈ box a
    · obtain ⟨a,ha⟩ := ha
      have hy : get a x ∈ barBox d \ cover i S (n+1) k :=
        ⟨(in_child a).mp ha,fun hy => hx.2 (.inr (mem_iUnion.mpr ⟨a,_,hy,put_get a x⟩))⟩
      have ht := (h n).transmit a _ hy.1
      rw [put_get] at ht
      rw [ht,replicas_at a hc ha,copy,← smul_add,ih hy,smul_zero]
    · push Not at ha
      rw [replicas_off hc ha,add_zero]
      exact (h n).vanishes x ⟨hx.1,fun hh => hx.2 (.inl hh)⟩ ha

theorem eventual_zero (h : ∀ n, Node i p (generation n) C (S n) (s n)) {x : X d}
    (hx : x ∈ barBox d \ joint i S) :
    ∀ᶠ k in atTop, background i p x + total i s 0 k x = 0 := by
  have hdec (n k : ℕ) : cover i S n (k+1) ⊆ cover i S n k := by
    induction k generalizing n with
    | zero => exact cover_inside (fun j => (h j).shape) n 1
    | succ k ih => exact union_subset_union Subset.rfl (spread_mono i (ih _))
  have han : Antitone (cover i S 0) := antitone_nat_of_succ_le (hdec 0)
  have hv : ¬∀ k, x ∈ cover i S 0 k := fun hy => hx.2 (mem_iInter.mpr hy)
  obtain ⟨k,hk⟩ := not_forall.mp hv
  filter_upwards [eventually_ge_atTop k] with j hj
  exact total_vanish h ⟨hx.1,fun hh => hk (han hj hh)⟩

end Milton.P9.Branch
