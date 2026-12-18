import Milton.P8.RigidBodies
import Mathlib.Tactic.Module

/-!
At a common point of two convex bodies in the plane, homothetic interior
balls have area proportional to the squared scale. In space a whole
edge supplies enough disjoint balls to give that same lower bound.
Each ball and its companion in the second body differ by one fixed
translation times the scale.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology Metric
open scoped Pointwise ENNReal

variable {d : ℕ} {s t : Set (X d)} {p q x y u v : X d} {r R τ : ℝ} {n : ℕ}

theorem short_combo (p q : X d) (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (1-a) • p + a • q ∈ ball p R := by
  have hc : Continuous (fun a : ℝ => (1-a) • p + a • q) := by fun_prop
  have ht : Tendsto (fun a : ℝ => (1-a) • p + a • q) (𝓝[>] 0) (𝓝 p) := by
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧ (1-a) • p + a • q ∈ ball p R := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),
      ht.eventually (ball_mem_nhds p hR)] with a h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  exact hh.exists

theorem Body.near_ball (hs : Body s) (hp : p ∈ s) (hR : 0 < R) :
    ∃ (x : X d) (r : ℝ), 0 < r ∧ ball x r ⊆ interior s ∩ ball p R := by
  obtain ⟨q,hq⟩ := hs.thick
  obtain ⟨a,ha,ha',he⟩ := short_combo p q hR
  have hi := hs.convex.combo_self_interior_mem_interior hp hq (sub_nonneg.mpr ha'.le)
    ha (sub_add_cancel _ _)
  exact ⟨_,Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_ball) _ ⟨hi,he⟩⟩

theorem near_intersection (hs : Body s) (ht : Body t) (hp : p ∈ s ∩ t)
    (he : d = 2 ∨ ∃ q ∈ s ∩ t, q ≠ p) (hR : 0 < R) :
    ∃ q ∈ s ∩ t, q ∈ ball p R ∧ (d = 2 ∨ q ≠ p) := by
  rcases he with hd | ⟨q,hq,hne⟩
  · exact ⟨p,hp,mem_ball_self hR,Or.inl hd⟩
  obtain ⟨a,ha,ha',he⟩ := short_combo p q hR
  refine ⟨_,(hs.convex.inter ht.convex) hp hq (sub_nonneg.mpr ha'.le) ha.le
    (sub_add_cancel _ _),he,Or.inr ?_⟩
  intro heq
  have hz : a • (q-p) = 0 := by
    rw [show a • (q-p) = (1-a) • p + a • q - p by module,heq,sub_self]
  exact (smul_ne_zero ha.ne' (sub_ne_zero.mpr hne)) hz

def ballCount (d n : ℕ) := if d = 2 then 1 else n

def edgePt (p q : X d) (τ : ℝ) (i : ℕ) : X d :=
  (1 - i*τ) • p + (i*τ) • q

def smallPocket (p q u : X d) (r τ : ℝ) (i : ℕ) : Set (X d) :=
  ((1-τ) • edgePt p q τ i) +ᵥ (τ • ball u r)

theorem smallPocket_open (p q u : X d) (r : ℝ) (hτ : 0 < τ) (i : ℕ) :
    IsOpen (smallPocket p q u r τ i) := (isOpen_ball.smul₀ hτ.ne').vadd _

theorem smallPocket_measure (p q u : X d) (r : ℝ) (hτ : 0 < τ) (i : ℕ) :
    volume (smallPocket p q u r τ i) = ENNReal.ofReal (τ^d) * volume (ball u r) := by
  rw [smallPocket,measure_vadd,Measure.addHaar_smul_of_nonneg _ hτ.le,
    Module.finrank_pi,Fintype.card_fin]

theorem smallPocket_real (p q u : X d) (r : ℝ) (hτ : 0 < τ) (i : ℕ) :
    volume.real (smallPocket p q u r τ i) = τ^d * volume.real (ball u r) := by
  rw [measureReal_def,smallPocket_measure _ _ _ _ hτ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hτ.le _)]
  rfl

theorem pockets_disjoint (hr : 0 < r) (hτ : 0 < τ) (hh : τ ≤ 1/2)
    (hsep : d = 2 ∨ 4*r ≤ ‖q-p‖) (u : X d) :
    Pairwise (Function.onFun Disjoint
      (fun i : Fin (ballCount d n) => smallPocket p q u r τ i.val)) := by
  intro i j hne
  rcases hsep with he | hs
  · have hi := i.isLt
    have hj := j.isLt
    simp only [ballCount,he,ite_true] at hi hj
    exact (hne (Fin.ext (by omega))).elim
  have hij : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rw [le_abs]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from mt Fin.ext hne) with hl | hl
    · right
      have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hl
      linarith
    · left
      have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hl
      linarith
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  change (1-τ) • edgePt p q τ j.val + τ • y =
    (1-τ) • edgePt p q τ i.val + τ • x at he
  have hc : τ • (y-x) =
      τ • ((1-τ) • (((i.val : ℝ) - (j.val : ℝ)) • (q-p))) := by
    apply Eq.symm
    calc
      _ = (1-τ) • edgePt p q τ i.val - (1-τ) • edgePt p q τ j.val := by
        unfold edgePt
        module
      _ = _ := by
        rw [smul_sub,sub_eq_sub_iff_add_eq_add]
        exact (he.symm.trans (add_comm _ _))
  have hn := congrArg norm hc
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hτ] at hn
  have hxy := mul_left_cancel₀ hτ.ne' hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-τ),
    norm_smul,Real.norm_eq_abs] at hxy
  have hxy' : ‖y-x‖ < 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right y x u).trans_lt
      ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)).trans_eq (by ring))
  apply hxy'.not_ge
  rw [hxy]
  calc
    _ = (1/2 : ℝ) * (1 * (4*r)) := by ring
    _ ≤ _ := mul_le_mul (by linarith)
      (mul_le_mul hij hs (by linarith) (abs_nonneg _)) (by linarith) (by linarith)

theorem edgePt_mem (hc : Convex ℝ s) (hp : p ∈ s) (hq : q ∈ s)
    {i : ℕ} (hi : i ≤ n) (hτ : 0 < τ) (hn : (n : ℝ)*τ = 1) :
    edgePt p q τ i ∈ s := by
  have hle : (i:ℝ)*τ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hτ.le).trans_eq hn
  exact hc hp hq (sub_nonneg.mpr hle) (by positivity) (sub_add_cancel _ _)

theorem pocket_pair (hs : Body s) (ht : Body t) (hp : p ∈ s ∩ t) (hq : q ∈ s ∩ t)
    (hp' : p ∈ ball p R) (hq' : q ∈ ball p R)
    (ha : ball u r ⊆ interior s ∩ ball p R) (hb : ball v r ⊆ interior t ∩ ball p R)
    (hτ : 0 < τ) (hh : τ ≤ 1/2) (hn : (n : ℝ) * τ = 1)
    {i : ℕ} (hi : i ≤ n) (hx : x ∈ smallPocket p q u r τ i) :
    x ∈ interior s ∩ ball p R ∧ x + τ • (v-u) ∈ interior t ∩ ball p R := by
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
  have hy' : y+(v-u) ∈ ball v r := by
    rw [mem_ball,dist_eq_norm,show y + (v-u)-v=y-u by abel,← dist_eq_norm]
    exact hy
  have hz := ha hy
  have hz' := hb hy'
  have hc : Convex ℝ (ball p R) := convex_ball p R
  have he := edgePt_mem hc hp' hq' hi hτ hn
  have hτ' : 0 ≤ 1-τ := by linarith
  change ((1-τ) • edgePt p q τ i + τ • y) ∈ _ ∧
    ((1-τ) • edgePt p q τ i + τ • y) + τ • (v-u) ∈ _
  rw [add_assoc,← smul_add]
  exact ⟨⟨hs.convex.combo_self_interior_mem_interior
      (edgePt_mem hs.convex hp.1 hq.1 hi hτ hn) hz.1 hτ' hτ (sub_add_cancel _ _),
      hc he hz.2 hτ' hτ.le (sub_add_cancel _ _)⟩,
    ⟨ht.convex.combo_self_interior_mem_interior
      (edgePt_mem ht.convex hp.2 hq.2 hi hτ hn) hz'.1 hτ' hτ (sub_add_cancel _ _),
      hc he hz'.2 hτ' hτ.le (sub_add_cancel _ _)⟩⟩

theorem pocket_volume (hd : dimOK d) (hr : 0 < r) (hτ : 0 < τ) (hh : τ ≤ 1/2)
    (hn : (n:ℝ)*τ=1) (hsep : d = 2 ∨ 4*r ≤ ‖q-p‖) (u : X d) :
    volume.real (⋃ i : Fin (ballCount d n), smallPocket p q u r τ i.val) =
      volume.real (ball u r) * τ^2 := by
  rw [measureReal_iUnion_fintype (pockets_disjoint hr hτ hh hsep u)
    (fun i => (smallPocket_open _ _ _ _ hτ _).measurableSet)
    (fun i => by
      rw [smallPocket_measure _ _ _ _ hτ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)]
  simp only [smallPocket_real _ _ _ _ hτ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rcases hd with rfl | rfl
  · simp [ballCount,mul_comm]
  · simp only [ballCount,show ¬(3:ℕ) = 2 by decide,ite_false]
    calc
      _ = (n*τ) * (volume.real (ball u r) * τ^2) := by ring
      _ = _ := by rw [hn,one_mul]

/-- Uniformly many paired points at arbitrarily small translation scales. -/
theorem contact_pockets (hd : dimOK d) (hs : Body s) (ht : Body t)
    (hp : p ∈ s ∩ t) (he : d = 2 ∨ ∃ q ∈ s ∩ t, q ≠ p) (hR : 0 < R) :
    ∃ (a : X d) (K : ℝ), 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ τ : ℝ,
      0 < τ → τ ≤ 1/2 → (n:ℝ)*τ = 1 →
      ∃ S : Set (X d), IsOpen S ∧ volume.real S = K*τ^2 ∧
        ∀ x ∈ S, x ∈ interior s ∩ ball p R ∧ x + τ • a ∈ interior t ∩ ball p R := by
  obtain ⟨q,hq,hq',hq''⟩ := near_intersection hs ht hp he hR
  obtain ⟨u,r₁,hr₁,h₁⟩ := hs.near_ball hp.1 hR
  obtain ⟨v,r₂,hr₂,h₂⟩ := ht.near_ball hp.2 hR
  obtain ⟨r,hr,hra,hrb,hsep⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ (d=2 ∨ 4*r ≤ ‖q-p‖) := by
    rcases hq'' with h | h
    · exact ⟨min r₁ r₂,lt_min hr₁ hr₂,min_le_left _ _,min_le_right _ _,Or.inl h⟩
    · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      refine ⟨min (min r₁ r₂) (‖q-p‖/4),lt_min (lt_min hr₁ hr₂) (by positivity),
        (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
        Or.inr ?_⟩
      linarith [min_le_right (min r₁ r₂) (‖q-p‖/4)]
  have hv : 0 < volume.real (ball u r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨u,mem_ball_self hr⟩).ne' measure_ball_ne_top
  refine ⟨v-u,_,hv,?_⟩
  intro n hn τ hτ hh hn'
  refine ⟨⋃ i : Fin (ballCount d n), smallPocket p q u r τ i.val,
    isOpen_iUnion fun _ => smallPocket_open _ _ _ _ hτ _,
    pocket_volume hd hr hτ hh hn' hsep u,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hle : i.val ≤ n := by
    have hi' := i.isLt
    unfold ballCount at hi'
    split at hi' <;> omega
  exact pocket_pair hs ht hp hq (mem_ball_self hR) hq'
    ((ball_subset_ball hra).trans h₁) ((ball_subset_ball hrb).trans h₂) hτ hh hn' hle hi

end Milton.P8.Rigid
