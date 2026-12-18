import Milton.Targets.P8
import Milton.P8.Work
import Milton.P8.Tensor

/-! The affine test and the two pure phase fractions. Both endpoints are
explicit whole-cell equilibria for every period lattice and both phases. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal
variable {d : ℕ} {D A B : Tensor d} {c : Cell d} {p : Phase}

theorem energy_const (c : Cell d) (D : Tensor d) (F : V d) :
    energy c D (fun _ => F) = c.frac * quad D F := by
  rw [energy, setIntegral_const, smul_eq_mul]
  rfl

theorem response_affine (h : response c p D A) (F : V d) :
    quad A F ≤ c.frac * quad D F :=
  (h.2 F).1 ⟨_, primal_const c p F, (energy_const c D F).symm⟩

theorem response_unique (ha : response c p D A) (hb : response c p D B) : A = B :=
  tensor_ext ha.1 hb.1 fun F => (ha.2 F).unique (hb.2 F)

/-- Jensen's inequality in the form needed at full solid fraction. -/
theorem full_energy_le {F : V d} {z : Field d} (hd : pd D) (hz : primal c p F z) :
    quad D F ≤ ∫ x, quad D (z x) ∂c.avg := by
  have hm := (primal_atMean hz).2.1
  have hi := integrable_inner hm (memLp_const (D F))
  have hq := integrable_inner hm (memLp_clm hm D)
  have hw : (∫ x, ⟪z x, D F⟫_ℝ ∂c.avg) = quad D F :=
    work hz (primal_const c p.other (D F))
  calc
    _ = ∫ x, (2 * ⟪z x, D F⟫_ℝ - quad D F) ∂c.avg := by
      rw [integral_sub (hi.const_mul (2:ℝ)) (integrable_const _), integral_const_mul, hw]
      simp
      ring
    _ ≤ _ := by
      apply integral_mono ((hi.const_mul (2:ℝ)).sub (integrable_const _)) hq
      intro x
      have hp := (pd_psd hd).2 (z x - F)
      rw [quad_sub_vec hd.1] at hp
      change 2 * ⟪z x, D F⟫_ℝ - quad D F ≤ quad D (z x)
      linarith

theorem frac_nonneg (c : Cell d) : 0 ≤ c.frac := measureReal_nonneg

theorem frac_le_one (c : Cell d) : c.frac ≤ 1 := measureReal_le_one

theorem restrict_zero (hf : c.frac = 0) : c.avg.restrict c.solid = 0 :=
  Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hf)

theorem restrict_one (hf : c.frac = 1) : c.avg.restrict c.solid = c.avg := by
  refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
  exact (prob_compl_eq_zero_iff₀ (μ := c.avg) c.measurable).mpr ((ENNReal.toReal_eq_one_iff _).mp hf)

theorem response_empty (p : Phase) (D : Tensor d) (hf : c.frac = 0) :
    response c p D 0 := by
  refine ⟨selfAdj_zero, fun F => IsLeast.isGLB ⟨⟨_, primal_const c p F, ?_⟩, ?_⟩⟩
  · rw [energy_const, hf, zero_mul, quad_zero]
  · rintro _ ⟨z, _, rfl⟩
    simp [quad_zero, energy, restrict_zero hf]

theorem response_full (p : Phase) (hd : pd D) (hf : c.frac = 1) :
    response c p D D := by
  refine ⟨hd.1, fun F => IsLeast.isGLB ⟨⟨_, primal_const c p F, ?_⟩, ?_⟩⟩
  · rw [energy_const, hf, one_mul]
  · rintro _ ⟨z, hz, rfl⟩
    rw [energy, restrict_one hf]
    exact full_energy_le hd hz

theorem response_zero (ha : response c p D A) (hf : c.frac = 0) : A = 0 :=
  response_unique ha (response_empty p D hf)

theorem response_one (hd : pd D) (ha : response c p D A) (hf : c.frac = 1) : A = D :=
  response_unique ha (response_full p hd hf)

def emptyCell (L : Lattice d) : Cell d :=
  ⟨L, ∅, MeasurableSet.empty.nullMeasurableSet, by intro _ _; rfl⟩

def fullCell (L : Lattice d) : Cell d :=
  ⟨L, Set.univ, MeasurableSet.univ.nullMeasurableSet, by intro _ _; rfl⟩

@[simp] theorem emptyCell_frac (L : Lattice d) : (emptyCell L).frac = 0 := by
  change (emptyCell L).avg.real ∅ = 0
  simp

@[simp] theorem fullCell_frac (L : Lattice d) : (fullCell L).frac = 1 := by
  change (fullCell L).avg.real univ = 1
  simp

private theorem cellTensors_singleton {f : ℝ}
    (h : ∀ c : Cell d, c.frac = f → response c p D A)
    (hc : ∀ L : Lattice d, ∃ c : Cell d, c.lattice = L ∧ c.frac = f) :
    cellTensors p D f = {A} ∧ ∀ L, fixedClosure p D f L = {A} := by
  have hall : ∀ L : Lattice d,
      {T | ∃ c : Cell d, c.lattice = L ∧ c.frac = f ∧ response c p D T} = {A} := by
    intro L
    ext T
    constructor
    · rintro ⟨c, _, hf, ht⟩
      exact response_unique ht (h c hf)
    · rintro rfl
      obtain ⟨c, heq, hf⟩ := hc L
      exact ⟨c, heq, hf, h c hf⟩
  refine ⟨?_, fun L => by rw [fixedClosure, hall, closure_singleton]⟩
  ext T
  constructor
  · rintro ⟨c, hf, ht⟩
    exact response_unique ht (h c hf)
  · rintro rfl
    obtain ⟨c, _, hf⟩ := hc (ContinuousLinearEquiv.refl ℝ _)
    exact ⟨c, hf, h c hf⟩

theorem endpoints_of_pd (p : Phase) (hd : pd D) : endpoints p D := by
  obtain ⟨a,ha⟩ := cellTensors_singleton (fun c => response_empty (c := c) p D)
    (fun L => ⟨emptyCell L, rfl, emptyCell_frac L⟩)
  obtain ⟨b,hb⟩ := cellTensors_singleton (fun c => response_full (c := c) p hd)
    (fun L => ⟨fullCell L, rfl, fullCell_frac L⟩)
  exact ⟨a,b,fun L => ⟨ha L,hb L⟩⟩

end Milton.P8
