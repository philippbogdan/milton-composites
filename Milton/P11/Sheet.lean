import Milton.P11.BendStrain

/-! A single closed periodic solid for all dilation tests. We keep all
points satisfying the bending estimates, also at both rotated copies.
No measurability assumption on the one-dimensional retained set is needed. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Milton.P8 MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

variable {b C : ℝ}

def keep (p : RodData b C) (K : ℝ) (x : X 2) : Prop :=
  ∀ n : ℕ, trace (dilation (disp p n) x) = 0 ∧
    ‖dilation (disp p n) x‖ ≤ K*(1/((n:ℝ)+1))

theorem keep_closed (p : RodData b C) (K : ℝ) : IsClosed {x | keep p K x} := by
  unfold keep
  rw [ofPred_forall]
  apply isClosed_iInter
  intro n
  have hd : Continuous (dilation (disp p n)) :=
    continuous_const.add ((symMap 2).continuous.comp
      (continuous_jac ((disp_smooth p n).of_le (by simp))))
  have ht : Continuous (fun x => trace (dilation (disp p n) x)) := by
    simp_rw [← eye_inner]
    exact continuous_const.inner hd
  exact (isClosed_eq ht continuous_const).inter (isClosed_le hd.norm continuous_const)

theorem keep_periodic (p : RodData b C) (K : ℝ) : periodic tri (keep p K) := by
  intro m x
  have hp (n : ℕ) := periodic_jac ((disp_smooth p n).of_le (by simp)) (disp_periodic p n) m x
  simp only [keep,dilation,hp]

def sheetSolid (p : RodData b C) (K : ℝ) : Set (X 2) :=
  {x | keep p K x ∧ keep p K (turn x) ∧ keep p K (turn.symm x)}

theorem sheetSolid_closed (p : RodData b C) (K : ℝ) : IsClosed (sheetSolid p K) := by
  have h := keep_closed p K
  exact h.inter ((h.preimage turn.continuous).inter (h.preimage turn.symm.continuous))

theorem sheetSolid_periodic (p : RodData b C) (K : ℝ) :
    periodic tri (fun x => x ∈ sheetSolid p K) := by
  have h := keep_periodic p K
  intro m x
  have ht := periodic_turn h m x
  have hu := periodic_turn_inv h m x
  simp only [Function.comp_apply] at ht hu
  simp only [sheetSolid,mem_ofPred_eq,h m x,ht,hu]

def sheet (p : RodData b C) (K : ℝ) : Cell 2 where
  lattice := tri
  solid := sheetSolid p K
  measurable := (sheetSolid_closed p K).measurableSet.nullMeasurableSet
  repeats := sheetSolid_periodic p K

theorem sheet_symmetric (p : RodData b C) (K : ℝ) : SymmetricCell (sheet p K) := by
  refine ⟨rfl,fun x => ?_⟩
  change turn x ∈ sheetSolid p K ↔ x ∈ sheetSolid p K
  simp only [sheetSolid,mem_ofPred_eq,turn_twice,turn.symm_apply_apply]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem sheet_trial (p : RodData b C) (K : ℝ) (n : ℕ) :
    Trial (sheet p K) (eye 2) (dilation (disp p n)) := by
  refine ⟨strain_smooth _ _ ((disp_smooth p n).of_le (by simp)) (disp_periodic p n),?_⟩
  exact Eventually.of_forall (fun x hx => (hx.1 n).1)

theorem sheet_cost (p : RodData b C) (K : ℝ) (n : ℕ) :
    cost (sheet p K) (dilation (disp p n)) ≤ (K*(1/((n:ℝ)+1)))^2 := by
  let c := sheet p K
  let r := K*(1/((n:ℝ)+1))
  calc
    _ ≤ ∫ _ in c.solid, r^2 ∂c.avg := by
      apply integral_mono_ae (sheet_trial p K n).integrable (integrable_const _)
      filter_upwards [ae_restrict_mem₀ c.measurable] with x hx
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.1 n).2 _
    _ ≤ r^2 := by
      rw [setIntegral_const,smul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one

theorem sheet_free (p : RodData b C) (K : ℝ) : Free (sheet p K) := by
  intro ε hε
  have h : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => (K*(1/((n:ℝ)+1)))^2) atTop (𝓝 0) := by
    simpa using (h.const_mul K).pow 2
  obtain ⟨n,hn⟩ := (h'.eventually_lt_const hε).exists
  exact ⟨_,sheet_trial p K n,(sheet_cost p K n).trans_lt hn⟩

theorem sheet_ready (p : RodData b C) :
    ∃ c : Cell 2, SymmetricCell c ∧ Free c ∧ ∀ z ∈ hex, Safe b p.S z → z ∈ c.solid := by
  obtain ⟨K,_,h⟩ := disp_cheap p
  have hm (z : X 2) (hz : z ∈ hex) (hs : Safe b p.S z) : keep p K z := fun n => h n z hz hs
  refine ⟨sheet p K,sheet_symmetric p K,sheet_free p K,fun z hz hs => ?_⟩
  refine ⟨hm z hz hs,hm _ (hex_turn hz) hs.cycle,?_⟩
  rw [← turn_twice]
  exact hm _ (hex_turn (hex_turn hz)) hs.cycle.cycle

end Milton.P11
