import Milton.P11.Quadratic
import Milton.Targets.P11
import Milton.P8.Work

/-!
Exact incompressibility. A dilation sequence on one cell and one
complementary shear estimate suffice under a rotation of order three.
-/

noncomputable section
namespace Milton.P11
open Milton.Elastic Milton.Porous Milton.P8 MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal

def Trial (c : Cell 2) (F : V 2) (z : Field 2) : Prop :=
  strain c F z ∧ ∀ᵐ x ∂c.avg, x ∈ c.solid → trace (z x) = 0

def cost (c : Cell 2) (z : Field 2) : ℝ :=
  ∫ x in c.solid, ⟪z x,z x⟫_ℝ ∂c.avg

def value (c : Cell 2) (F : V 2) : ℝ :=
  sInf {r : ℝ | ∃ z, Trial c F z ∧ r = cost c z}

/-- Exact zero bulk in one fixed cell. No minimizing field is required. -/
def Free (c : Cell 2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z, Trial c (eye 2) z ∧ cost c z < ε

/-- A lower bound for the diagonal deviatoric test. -/
def Stiff (c : Cell 2) : Prop :=
  ∃ r : ℝ, 8/5 < r ∧ ∀ z, Trial c (shear 1 0) z → r ≤ cost c z

variable {c : Cell 2} {F H : V 2} {z y : Field 2}

theorem Trial.const (c : Cell 2) (a b : ℝ) :
    Trial c (shear a b) (fun _ => shear a b) :=
  ⟨strain_const c _, Eventually.of_forall fun _ _ => trace_shear _ _⟩

theorem Trial.add (hz : Trial c F z) (hy : Trial c H y) :
    Trial c (F+H) (z+y) := by
  refine ⟨strain_add hz.1 hy.1, ?_⟩
  filter_upwards [hz.2,hy.2] with x hx ht h
  rw [Pi.add_apply, ← eye_inner, inner_add_right, eye_inner, eye_inner, hx h, ht h, add_zero]

theorem Trial.smul (hz : Trial c F z) (a : ℝ) :
    Trial c (a • F) (a • z) := by
  refine ⟨strain_smul hz.1 a, ?_⟩
  filter_upwards [hz.2] with x hx h
  rw [Pi.smul_apply, ← eye_inner, tensor_inner_smul_right, eye_inner, hx h, mul_zero]

theorem Free.all (hc : Free c) (F : V 2) : ∃ z, Trial c F z := by
  obtain ⟨y,hy,_⟩ := hc 1 one_pos
  have h := (Trial.const c ((F.val (0,0) - F.val (1,1))/2) (F.val (0,1))).add
    (hy.smul (trace F / 2))
  rw [← plane_decomp F] at h
  exact ⟨_,h⟩

theorem cost_nonneg (c : Cell 2) (z : Field 2) : 0 ≤ cost c z :=
  integral_nonneg (fun _ => real_inner_self_nonneg)

theorem Free.glb (hc : Free c) (F : V 2) :
    IsGLB {r : ℝ | ∃ z, Trial c F z ∧ r = cost c z} (value c F) := by
  obtain ⟨z,hz⟩ := hc.all F
  refine isGLB_csInf ⟨cost c z,z,hz,rfl⟩ ⟨0,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact cost_nonneg _ _

theorem Free.nonneg (hc : Free c) (F : V 2) : 0 ≤ value c F := by
  apply (hc.glb F).2
  rintro _ ⟨_,_,rfl⟩
  exact cost_nonneg _ _

theorem Free.le (hc : Free c) (hz : Trial c F z) : value c F ≤ cost c z :=
  (hc.glb F).1 ⟨_,hz,rfl⟩

theorem Free.zero (hc : Free c) : value c (eye 2) = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => ?_) (hc.nonneg _)
  obtain ⟨z,hz,hl⟩ := hc _ hp
  exact (hc.le hz).not_gt hl

theorem Trial.integrable (hz : Trial c F z) :
    Integrable (fun x => ⟪z x,z x⟫_ℝ) (c.avg.restrict c.solid) :=
  (integrable_inner hz.1.1.2.1 hz.1.1.2.1).integrableOn

theorem cost_pair (hz : Trial c F z) (hy : Trial c H y) (a b : ℝ) :
    cost c (a • z + b • y) + cost c ((-b) • z + a • y) =
    (a^2+b^2) * (cost c z + cost c y) := by
  unfold cost
  rw [← integral_add ((hz.smul a).add (hy.smul b)).integrable
    ((hz.smul (-b)).add (hy.smul a)).integrable,
    ← integral_add hz.integrable hy.integrable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
    tensor_inner_smul_left, tensor_inner_smul_right]
  ring

theorem Free.pairBound (hc : Free c) : PairBound (value c) := by
  intro a b F H
  let r := a^2 + b^2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h : Tendsto (fun ε => r*((value c F+ε)+(value c H+ε))) (𝓝[>] (0:ℝ))
      (𝓝 (r * (value c F + value c H))) := by
    have ht : Continuous (fun ε => r*((value c F+ε)+(value c H+ε))) := by fun_prop
    simpa using ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨_,⟨z,hz,rfl⟩,_,hl⟩ := (hc.glb F).exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨_,⟨y,hy,rfl⟩,_,hk⟩ := (hc.glb H).exists_between (lt_add_of_pos_right _ hε)
  refine (add_le_add (hc.le ((hz.smul a).add (hy.smul b)))
    (hc.le ((hz.smul (-b)).add (hy.smul a)))).trans ?_
  rw [cost_pair hz hy]
  exact mul_le_mul_of_nonneg_left (add_le_add hl.le hk.le) hr

theorem Free.incompressible_of_turn (hc : Free c) (hr : ThirdTurn (value c))
    {μ : ℝ} (hμ : 0 < μ) :
    incompressible c μ 0 (μ * value c (shear 1 0) / 2) := by
  let M := μ * value c (shear 1 0) / 2
  refine ⟨iso 2 0 M, iso_isotropic 2 _ _, ?_⟩
  intro F
  have he : quad (iso 2 0 M) F = 2 * μ * value c F := by
    rw [hc.pairBound.isotropic_zero hc.nonneg hr hc.zero F, (iso_isotropic _ _ _).2,
      (iso_isotropic _ _ _).2]
    dsimp [M]
    ring
  rw [he]
  have hp : 0 < 2 * μ := by positivity
  constructor
  · rintro _ ⟨z,hz,ht,rfl⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hc.le ⟨hz,ht⟩) hp.le
  · intro r hr'
    rw [← div_le_iff₀' hp]
    apply (hc.glb F).2
    rintro _ ⟨z,hz,rfl⟩
    rw [div_le_iff₀' hp]
    unfold cost
    rw [← integral_const_mul]
    exact hr' ⟨z,hz.1,hz.2,rfl⟩

theorem Stiff.pos (hs : Stiff c) : 0 < c.frac := by
  obtain ⟨r,hr,h⟩ := hs
  have ht := h _ (Trial.const c 1 0)
  rw [cost, setIntegral_const, smul_eq_mul, shear_inner] at ht
  unfold Cell.frac
  linarith

theorem Free.lt_one (hc : Free c) : c.frac < 1 := by
  refine lt_of_le_of_ne measureReal_le_one (fun he => ?_)
  have ha : ∀ᵐ x ∂c.avg, x ∈ c.solid := ae_iff.mpr
    ((prob_compl_eq_zero_iff₀ (μ := c.avg) c.measurable).mpr ((ENNReal.toReal_eq_one_iff _).mp he))
  obtain ⟨z,hz,_⟩ := hc 1 one_pos
  have htr : (∫ x, ⟪eye 2,z x⟫_ℝ ∂c.avg) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha,hz.2] with x hx hh
    exact (eye_inner (z x)).trans (hh hx)
  rw [integral_inner (hz.1.1.2.1.integrable (by norm_num)), hz.1.1.2.2,
    eye_inner, trace_eye] at htr
  norm_num at htr


theorem answer_of_cell (hc : Free c) (hs : Stiff c) (hr : ThirdTurn (value c)) :
    Answer := by
  intro μ hμ
  refine ⟨c, μ * value c (shear 1 0) / 2, hs.pos, hc.lt_one, ?_,
    hc.incompressible_of_turn hr hμ⟩
  obtain ⟨r,hr',hs'⟩ := hs
  have hl : r ≤ value c (shear 1 0) := by
    apply (hc.glb _).2
    rintro _ ⟨z,hz,rfl⟩
    exact hs' z hz
  linarith [mul_lt_mul_of_pos_left (hr'.trans_le hl) hμ]

end Milton.P11
