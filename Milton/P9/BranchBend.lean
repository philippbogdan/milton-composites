import Milton.P9.BranchMotion

/-! Concentrate the entire transverse jump on one chosen generation.
The region for each estimate contains the same limiting joint. -/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {u w : X d → X d} {U T : Set (X d)}
  {S : ℕ → Set (X d)} {C : ℝ} {p : ℝ → ℝ} {σ : ℕ → Field d}

private theorem setIntegral_drop (hu : IsCompact U) (ht : IsCompact T)
    (hf : ∀ x ∈ T, workAt w x = 0) :
    (∫ x in U ∪ T, workAt w x) = ∫ x in U, workAt w x := by
  rw [← integral_indicator (hu.union ht).measurableSet,← integral_indicator hu.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem (mem_union_left _ hx),indicator_of_mem hx]
  by_cases ht' : x ∈ T
  · rw [indicator_of_mem (mem_union_right _ ht'),indicator_of_notMem hx,hf x ht']
  · simp [indicator,hx,ht']

def bendFactor (d : ℕ) : ℝ := (2:ℝ)^(d-1) * radius d ^ d * ((radius d)⁻¹)^2

theorem bend_pos (d : ℕ) : 0 < bendFactor d := by
  have := radius_pos d
  unfold bendFactor
  positivity

theorem bend_small (hd : 2 ≤ d) : bendFactor d / (21/10) < 1 := by
  have he : bendFactor d = 2 * (2*radius d)^(d-2) := by
    have hr := (radius_pos d).ne'
    have hp : radius d ^ d = radius d ^ (d-2) * radius d ^ 2 := by
      rw [← pow_add,Nat.sub_add_cancel hd]
    have ht : (2:ℝ)^(d-1) = 2 * 2^(d-2) := by rw [← pow_succ',show d-2+1 = d-1 by omega]
    rw [bendFactor,ht,hp,mul_pow]
    field_simp
  have hl : (2*radius d)^(d-2) ≤ 1 :=
    pow_le_one₀ (mul_nonneg zero_le_two (radius_pos d).le) (by linarith only [radius_half d])
  rw [he]
  linarith only [hl]

theorem bend_rate (k : ℕ) : (21/10:ℝ)^k ≤ 4 * 4^(generation k) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ 0)).mp
  calc
    _ = ((21/10:ℝ)^7)^k := by rw [← pow_mul,← pow_mul,mul_comm k 7]
    _ ≤ ((4:ℝ)^4)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (4:ℝ)^(4*k) := (pow_mul ..).symm
    _ ≤ (4:ℝ)^((generation k + 1)*7) := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold generation
      omega
    _ = _ := by rw [pow_mul,pow_succ' (4:ℝ) (generation k)]

private theorem bend_spread (i : Fin d) (hc : IsCompact U) (hi : U ⊆ barBox d)
    (hw : ContDiff ℝ ∞ w)
    (he : ∀ (a : Child i) y, y ∈ barBox d →
      workAt w (put a y) = (radius d)⁻¹ ^ 2 * workAt u y) :
    (∫ x in spread i U, workAt w x) = bendFactor d * (∫ y in U, workAt u y) := by
  have hcomp (a : Child i) := hc.image (smooth_put a).continuous
  have hdis : Pairwise (fun a b : Child i => Disjoint (put a '' U) (put b '' U)) :=
    fun _ _ hab => (disjoint_box hab).mono (image_mono hi) (image_mono hi)
  rw [spread,integral_iUnion_fintype (f := workAt w) (fun a => (hcomp a).measurableSet)
    hdis (fun a => (work_cont hw).continuousOn.integrableOn_compact (hcomp a))]
  have ha (a : Child i) : (∫ x in put a '' U, workAt w x) =
      radius d ^ d * ((radius d)⁻¹ ^ 2 * ∫ y in U, workAt u y) := by
    rw [setIntegral_put a hc]
    apply congrArg (radius d ^ d * ·)
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hc.measurableSet
    exact fun y hy => he a y (hi hy)
  simp only [ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,child_count,Nat.cast_pow,
    Nat.cast_ofNat,bendFactor]
  ring

theorem motion_level (h : ∀ n, Node i p (generation n) C (S n) (σ n)) {v : X d} (hv : v i = 0)
    (n k : ℕ) :
    ∃ w, Motion i v w ∧ (∫ x in cover i S n (k+1), workAt w x) ≤
      bendFactor d ^ k * (C * ‖v‖^2 / 4^(generation (n+k))) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨w,hw,hl,hr,hb⟩ := (h n).bend v hv
    refine ⟨w,⟨hw,hl,fun x hx => hr x (by linarith only [hx])⟩,?_⟩
    have hz : ∀ x ∈ spread i (barBox d), workAt w x = 0 := by
      intro x hx
      obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hx
      have ht : -1/2 < put a y i := by
        rw [put_axial]
        have ha := mul_le_mul_of_nonneg_left (abs_le.mp (in_box_iff.mp hy i)).1 (radius_pos d).le
        linarith only [ha,radius_half d]
      apply work_zero (v := v)
      filter_upwards [((continuous_apply i).tendsto (put a y)).eventually_const_lt ht] with x hx'
      exact hr x hx'.le
    rw [cover,cover,setIntegral_drop (shape_compact (h n).shape)
      (spread_compact i (show IsCompact (barBox d) from isCompact_Icc)) hz,pow_zero,one_mul,
      Nat.add_zero]
    exact hb
  | succ k ih =>
    obtain ⟨u,hu,hb⟩ := ih (n+1)
    obtain ⟨w,hw,hz,he⟩ := extend_motion hu
    refine ⟨w,hw,?_⟩
    have hc := cover_compact (fun j => (h j).shape) (n+1) (k+1)
    have hi := cover_inside (fun j => (h j).shape) (n+1) (k+1)
    rw [cover,union_comm,setIntegral_drop (spread_compact i hc) (shape_compact (h n).shape)
      (fun x hx => hz x ((h n).clear x hx)),bend_spread i hc hi hw.smooth he,
      pow_succ',mul_assoc]
    rw [show n+1+k = n+(k+1) by omega] at hb
    exact mul_le_mul_of_nonneg_left hb (bend_pos d).le

theorem joint_bend (hd : 2 ≤ d) (hC : 0 < C) (h : ∀ n, Node i p (generation n) C (S n) (σ n))
    (v : X d) (hv : v i = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Motion i v w ∧ (∫ x in joint i S, workAt w x) ≤ ε := by
  have ht : Tendsto (fun k : ℕ => (bendFactor d/(21/10))^k * (4 * (C * ‖v‖^2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (bend_pos d).le
      (by norm_num)) (bend_small hd)).mul_const (4 * (C * ‖v‖^2))
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨w,hw,he⟩ := motion_level h hv 0 k
  refine ⟨w,hw,?_⟩
  have hi : IntegrableOn (workAt w) (cover i S 0 (k+1)) volume :=
    (work_cont hw.smooth).continuousOn.integrableOn_compact
      (cover_compact (fun j => (h j).shape) 0 (k+1))
  apply (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => iInter_subset (cover i S 0) (k+1) hx)).trans
  apply he.trans
  rw [zero_add]
  apply le_trans _ hk.le
  have hr := bend_pos d
  rw [div_pow]
  calc
    _ = (bendFactor d ^ k * (C * ‖v‖^2)) / (4:ℝ)^generation k := by ring
    _ ≤ (bendFactor d ^ k * (C * ‖v‖^2)) / ((21/10:ℝ)^k / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact bend_rate _))
    _ = _ := by ring

end Milton.P9.Branch
