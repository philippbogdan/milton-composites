import Milton.Common.Compact
import Milton.Common.Periodic.Field
import Milton.Common.Periodic.Modes

/-! Realization of the two local energies by inverse operators on L². -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {W : Density d} {h : ℝ} {K : Lattice d} {p : Pair d}

structure Law (W : Density d) (h : ℝ) where
  op : Sign → L2Field d →L[ℝ] L2Field d
  symm : ∀ σ x y, ⟪x, op σ y⟫_ℝ = ⟪op σ x, y⟫_ℝ
  coercive : ∀ σ x, h⁻¹ * ‖x‖ ^ 2 ≤ ⟪x, op σ x⟫_ℝ
  inverse : ∀ σ x, op σ.flip (op σ x) = x
  integrable : ∀ σ {z : Wave d}, MemLp z 2 volume → Integrable (fun t => W σ t (z t)) volume
  integral : ∀ σ {z : Wave d} (hz : MemLp z 2 volume),
    ⟪hz.toLp z, op σ (hz.toLp z)⟫_ℝ = ∫ t, W σ t (z t)

theorem Good.pos (hw : Good W h) : 0 < h := zero_lt_one.trans_le hw.1

theorem Good.law (hw : Good W h) : Nonempty (Law W h) := by
  have hh := hw.pos
  obtain ⟨_, P, hm, hp, hw⟩ := hw
  let a (σ : Sign) (t : T d) := pick (P t) σ
  have ham (σ : Sign) : AEStronglyMeasurable (a σ) volume :=
    (continuous_pick σ).comp_aestronglyMeasurable hm
  have han (σ : Sign) (t : T d) : ‖a σ t‖ ≤ h := by
    have hb := (hp t).2.norm_le hh (hp t).1
    rw [Prod.norm_def, max_le_iff] at hb
    cases σ
    · exact hb.1
    · exact hb.2
  choose A he using (fun σ => Milton.Periodic.multiplier_exists (ham σ) (han σ))
  refine ⟨⟨A, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro σ
    apply multiplier_symmetric (he σ)
    intro t
    cases σ
    · exact (hp t).1.1.1
    · exact (hp t).1.2.1.1
  · intro σ
    exact multiplier_coercive (he σ) (fun t F => ((hp t).2 σ F).1)
  · intro σ x
    apply Lp.ext
    filter_upwards [he σ.flip (A σ x), he σ x] with t h₁ h₂
    rw [h₁, h₂]
    cases σ
    · exact ((hp t).1.2.2 (x t)).1
    · exact ((hp t).1.2.2 (x t)).2
  · intro σ z hz
    simp only [hw]
    exact multiplier_integrable (he σ) hz
  · intro σ z hz
    simp only [hw]
    exact multiplier_integral (he σ) hz

theorem Good.integrable (hw : Good W h) (σ : Sign) {z : Wave d} (hz : MemLp z 2 volume) :
    Integrable (fun t => W σ t (z t)) volume :=
  hw.law.some.integrable σ hz

theorem Good.bound (hw : Good W h) (σ : Sign) (t : T d) (F : V d) :
    h⁻¹ * ‖F‖ ^ 2 ≤ W σ t F ∧ W σ t F ≤ h * ‖F‖ ^ 2 := by
  obtain ⟨_, P, _, hp, he⟩ := hw
  rw [he]
  exact (hp t).2 σ F

theorem trial.norm_le {F : V d} {σ : Sign} {z : Wave d} (hz : trial K σ F z) :
    ‖F‖^2 ≤ ∫ t, ‖z t‖^2 := by
  have hi : (∫ t, ‖z t - F‖^2) =
      (∫ t, ‖z t‖^2) - 2 * ⟪F, F⟫_ℝ + ‖F‖^2 := by
    have hl := hz.memLp.integrable (by norm_num)
    have ha : Integrable (fun t => ⟪F, z t⟫_ℝ) volume :=
      (innerSL ℝ F).integrable_comp hl
    simp_rw [norm_sub_sq_real, real_inner_comm F _]
    have hib : Integrable (fun t => ‖z t‖^2 - 2 * ⟪F, z t⟫_ℝ) volume :=
      hz.memLp.norm.integrable_sq.sub (ha.const_mul 2)
    rw [integral_add hib (integrable_const _),
      integral_sub hz.memLp.norm.integrable_sq (ha.const_mul 2), integral_const_mul,
      integral_inner hl, hz.integral]
    simp
  rw [real_inner_self_eq_norm_sq] at hi
  have hn : 0 ≤ ∫ t, ‖z t - F‖^2 := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- A single layout gives both signed estimates for every loading. -/
theorem effective_bracket (hw : Good W h) (he : effective K W p) : Bracket h p := by
  intro σ F
  obtain ⟨hl,hu⟩ := he.2 σ F
  constructor
  · apply hu
    rintro r ⟨z,hz,hi,rfl⟩
    calc
      _ ≤ h⁻¹ * (∫ t, ‖z t‖^2) :=
        mul_le_mul_of_nonneg_left hz.norm_le (inv_pos.mpr hw.pos).le
      _ ≤ ∫ t, W σ t (z t) := by
        rw [← integral_const_mul]
        exact integral_mono (hz.memLp.norm.integrable_sq.const_mul _) hi
          (fun t => (hw.bound σ t _).1)
  · have hi := hw.integrable σ (memLp_const F)
    refine le_trans (hl (show (∫ t, W σ t F) ∈ _ from
      ⟨_, trial_const K σ F, hi, rfl⟩)) ?_
    simpa using integral_mono hi (integrable_const (h * ‖F‖^2))
      (fun t => (hw.bound σ t F).2)

end Milton.Bounds
