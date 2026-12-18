import Milton.Common.Periodic.Model
import Milton.P8.Tensor
import Mathlib.Tactic.FieldSimp

/-!
A common bound for stiffness and compliance, compactness in the product
operator norm and preservation of the inverse relation throughout closure.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8 Set
open scoped InnerProductSpace

variable {d : ℕ} {C S : Tensor d} {h : ℝ} {p : Pair d}

/-- Both signs admit the same quadratic duality estimate. -/
theorem inverses.symm (hp : inverses C S) : inverses S C :=
  ⟨hp.2.1, hp.1, fun F => ⟨(hp.2.2 F).2, (hp.2.2 F).1⟩⟩

theorem inverses.dual_gap (hp : inverses C S) (F G : V d) :
    quad C F + quad S G - 2 * ⟪F,G⟫_ℝ = quad C (F - S G) := by
  rw [quad_sub_vec hp.1.1]
  have heq : quad C (S G) = quad S G := by
    rw [quad, (hp.2.2 G).2, real_inner_comm]
    rfl
  rw [heq, (hp.2.2 G).2]
  ring

theorem inverses.fenchel (hp : inverses C S) (F G : V d) :
    2 * ⟪F,G⟫_ℝ ≤ quad C F + quad S G := by
  rw [← sub_nonneg, hp.dual_gap]
  exact (pd_psd hp.1).2 _

theorem inverses.fenchel_eq (hp : inverses C S) (F G : V d) :
    quad C F + quad S G = 2 * ⟪F,G⟫_ℝ ↔ C F = G := by
  rw [← sub_eq_zero, hp.dual_gap, quad_eq_zero_iff (pd_psd hp.1), map_sub,
    (hp.2.2 G).2, sub_eq_zero]

theorem quad_le_norm_bound (hC : ‖C‖ ≤ h) (F : V d) :
    quad C F ≤ h * ‖F‖ ^ 2 := calc
  _ ≤ ‖F‖ * ‖C F‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  _ ≤ ‖F‖ * (h * ‖F‖) :=
    mul_le_mul_of_nonneg_left ((C.le_opNorm F).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (norm_nonneg _)
  _ = _ := by ring

theorem inverses.bracket_one (hp : inverses C S) (hh : 0 < h)
    (hC : ‖C‖ ≤ h) (hS : ‖S‖ ≤ h) (F : V d) :
    h⁻¹ * ‖F‖ ^ 2 ≤ quad C F ∧ quad C F ≤ h * ‖F‖ ^ 2 := by
  refine ⟨?_, quad_le_norm_bound hC F⟩
  have hf := hp.fenchel F (h⁻¹ • F)
  rw [v_inner_smul_right, real_inner_self_eq_norm_sq, quad_smul_vec] at hf
  have hu := mul_le_mul_of_nonneg_left (quad_le_norm_bound hS F) (sq_nonneg h⁻¹)
  have hi : h⁻¹ ^ 2 * (h * ‖F‖ ^ 2) = h⁻¹ * ‖F‖ ^ 2 := by field_simp
  rw [hi] at hu
  linarith

theorem inverses.bracket (hp : inverses C S) (hh : 0 < h)
    (hC : ‖C‖ ≤ h) (hS : ‖S‖ ≤ h) : Bracket h (C,S) := by
  intro σ F
  cases σ
  · exact hp.bracket_one hh hC hS F
  · exact hp.symm.bracket_one hh hS hC F

theorem inverses_bracket (hp : inverses C S) :
    Bracket (max 1 (max ‖C‖ ‖S‖)) (C,S) :=
  hp.bracket (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

theorem continuous_pick (σ : Sign) : Continuous (fun p : Pair d => pick p σ) := by
  cases σ
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_quad (F : V d) : Continuous (fun C : Tensor d => quad C F) :=
  continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem closed_forall {α ι : Type*} [TopologicalSpace α] {P : α → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

theorem isClosed_selfAdj : IsClosed {C : Tensor d | selfAdj C} := by
  unfold selfAdj
  apply closed_forall
  intro F
  apply closed_forall
  intro G
  exact isClosed_eq
    (continuous_const.inner (continuous_id.clm_apply continuous_const))
    ((continuous_id.clm_apply continuous_const).inner continuous_const)

theorem isClosed_bracket (h : ℝ) : IsClosed {p : Pair d | Bracket h p} := by
  unfold Bracket
  apply closed_forall
  intro σ
  apply closed_forall
  intro F
  have hc := (continuous_quad F).comp (continuous_pick σ)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem Bracket.pos (hb : Bracket h p) (hh : 0 < h) (σ : Sign) (F : V d) (hF : F ≠ 0) :
    0 < quad (pick p σ) F :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr hh) (sq_pos_of_pos (norm_pos_iff.mpr hF))) (hb σ F).1

theorem isClosed_inverses_bracket (hh : 0 < h) :
    IsClosed {p : Pair d | inverses p.1 p.2 ∧ Bracket h p} := by
  have hs : IsClosed {p : Pair d | selfAdj p.1 ∧ selfAdj p.2} :=
    (isClosed_selfAdj.preimage continuous_fst).inter (isClosed_selfAdj.preimage continuous_snd)
  have hi : IsClosed {p : Pair d | ∀ F, p.2 (p.1 F) = F ∧ p.1 (p.2 F) = F} := by
    apply closed_forall
    intro F
    exact (isClosed_eq (continuous_snd.clm_apply (continuous_fst.clm_apply continuous_const))
      continuous_const).inter (isClosed_eq
        (continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)) continuous_const)
  convert (hs.inter hi).inter (isClosed_bracket h) using 1
  ext p
  exact ⟨fun ⟨hp, hb⟩ => ⟨⟨⟨hp.1.1, hp.2.1.1⟩, hp.2.2⟩, hb⟩,
    fun ⟨⟨⟨ha, hb⟩, hi⟩, hm⟩ =>
      ⟨⟨⟨ha, hm.pos hh .plus⟩, ⟨hb, hm.pos hh .minus⟩, hi⟩, hm⟩⟩

private theorem bound_one (hp : inverses C S) (hh : 0 < h)
    (hC : ∀ F, quad C F ≤ h * ‖F‖ ^ 2)
    (hS : ∀ F, h⁻¹ * ‖F‖ ^ 2 ≤ quad S F) : ‖C‖ ≤ h := by
  refine C.opNorm_le_bound hh.le fun F => ?_
  have hcf : quad S (C F) = quad C F := by
    rw [quad, (hp.2.2 F).1, real_inner_comm]
    rfl
  have hle := (hS (C F)).trans (hcf.le.trans (hC F))
  rw [inv_mul_le_iff₀ hh, ← mul_assoc, ← sq, ← mul_pow] at hle
  exact le_of_sq_le_sq hle (mul_nonneg hh.le (norm_nonneg _))

theorem Bracket.norm_le (hb : Bracket h p) (hh : 0 < h) (hp : inverses p.1 p.2) :
    ‖p‖ ≤ h := by
  rw [Prod.norm_def]
  exact max_le
    (bound_one hp hh (fun F => (hb .plus F).2) (fun F => (hb .minus F).1))
    (bound_one hp.symm hh (fun F => (hb .minus F).2) (fun F => (hb .plus F).1))

variable {A : Family d}

theorem mem_inverses_bracket (h : ℝ) (hh : 1 ≤ h)
    (hb : ∀ p K W, A W → effective K W p → Bracket h p)
    (hp : p ∈ pairs A) : inverses p.1 p.2 ∧ Bracket h p := by
  apply closure_minimal _ (isClosed_inverses_bracket (zero_lt_one.trans_le hh)) hp
  rintro p ⟨K, W, hW, he⟩
  exact ⟨he.1, hb p K W hW he⟩

theorem inverses_of_mem (h : ℝ) (hh : 1 ≤ h)
    (hb : ∀ p K W, A W → effective K W p → Bracket h p) :
    ∀ p ∈ pairs A, inverses p.1 p.2 :=
  fun _ hp => (mem_inverses_bracket h hh hb hp).1

theorem compact_pairs (h : ℝ) (hh : 1 ≤ h)
    (hb : ∀ p K W, A W → effective K W p → Bracket h p) :
    IsCompact (pairs A) := by
  have hs : IsClosed (pairs A) := isClosed_closure
  let _ : ProperSpace (Pair d) := FiniteDimensional.proper ℝ (Pair d)
  have hc : IsCompact (Metric.closedBall (0 : Pair d) h) := isCompact_closedBall _ _
  refine hc.of_isClosed_subset hs ?_
  intro p hp
  obtain ⟨hi, hb'⟩ := mem_inverses_bracket h hh hb hp
  rw [Metric.mem_closedBall]
  refine (dist_zero_right p).le.trans ?_
  exact hb'.norm_le (zero_lt_one.trans_le hh) hi

end Milton.Bounds
