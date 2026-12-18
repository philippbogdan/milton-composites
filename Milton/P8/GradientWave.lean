import Milton.P8.Tensor
import Milton.P8.Jump
import Milton.Common.SmoothElastic
import Milton.Common.WaveBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Frequency identities on a physical lattice. Trigonometric functions of
the reciprocal coordinates are smooth periodic tests on the cover.
The differentiation factor is kept separate from the wave vector.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff

variable {d : ℕ} {c : Cell d} {L : Lattice d} {p : Phase} {F : V d} {z : Field d}
variable {k : Fin d → ℤ}

def phaseMap (L : Lattice d) (k : Fin d → ℤ) : X d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := wave L k
    map_add' := by
      intro x y
      simp only [wave, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simp only [wave, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm r]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring }

def cw (L : Lattice d) (k : Fin d → ℤ) (x : X d) := Real.cos (wave L k x)
def sw (L : Lattice d) (k : Fin d → ℤ) (x : X d) := Real.sin (wave L k x)

theorem cw_smooth (L : Lattice d) (k : Fin d → ℤ) : ContDiff ℝ ∞ (cw L k) :=
  (phaseMap L k).contDiff.cos

theorem sw_smooth (L : Lattice d) (k : Fin d → ℤ) : ContDiff ℝ ∞ (sw L k) :=
  (phaseMap L k).contDiff.sin

theorem wave_period (L : Lattice d) (k n : Fin d → ℤ) (x : X d) :
    wave L k (x + L (fun i => ↑(n i))) =
      wave L k x + (↑(∑ i, k i * n i) : ℝ) * (2 * Real.pi) := by
  change phaseMap L k _ = phaseMap L k _ + _
  rw [map_add]
  congr 1
  change 2 * Real.pi * (∑ i, (k i : ℝ) * L.symm (L (fun j => ↑(n j))) i) = _
  rw [L.symm_apply_apply, mul_comm]
  push_cast
  rfl

theorem cw_periodic (L : Lattice d) (k : Fin d → ℤ) : periodic L (cw L k) := by
  intro n x
  rw [cw, wave_period, Real.cos_add_int_mul_two_pi]
  rfl

theorem sw_periodic (L : Lattice d) (k : Fin d → ℤ) : periodic L (sw L k) := by
  intro n x
  rw [sw, wave_period, Real.sin_add_int_mul_two_pi]
  rfl

theorem fderiv_cw (L : Lattice d) (k : Fin d → ℤ) (x : X d) (j : Fin d) :
    fderiv ℝ (cw L k) x (Pi.single j 1) =
      -sw L k x * (2 * Real.pi * waveVector L k j) := by
  rw [show fderiv ℝ (cw L k) x = _ from ((phaseMap L k).hasFDerivAt.cos).fderiv]
  rfl

theorem fderiv_sw (L : Lattice d) (k : Fin d → ℤ) (x : X d) (j : Fin d) :
    fderiv ℝ (sw L k) x (Pi.single j 1) =
      cw L k x * (2 * Real.pi * waveVector L k j) := by
  rw [show fderiv ℝ (sw L k) x = _ from ((phaseMap L k).hasFDerivAt.sin).fderiv]
  rfl

variable {u v : X d → ℝ} {a : ℝ}

/-- Two conjugate scalar modes, in either order. -/
structure WavePair (L : Lattice d) (k : Fin d → ℤ) (u v : X d → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  smooth' : ContDiff ℝ ∞ v
  per : periodic L u
  per' : periodic L v
  deriv : ∀ x j, fderiv ℝ u x (Pi.single j 1) = v x * (a * waveVector L k j)
  deriv' : ∀ x j, fderiv ℝ v x (Pi.single j 1) = u x * (-a * waveVector L k j)
  ne : a ≠ 0

theorem WavePair.flip (h : WavePair L k u v a) : WavePair L k v u (-a) :=
  ⟨h.smooth', h.smooth, h.per', h.per, h.deriv', by simpa only [neg_neg] using h.deriv,
    neg_ne_zero.mpr h.ne⟩

theorem sw_pair (L : Lattice d) (k : Fin d → ℤ) :
    WavePair L k (sw L k) (cw L k) (2 * Real.pi) := by
  refine ⟨sw_smooth L k, cw_smooth L k, sw_periodic L k, cw_periodic L k,
    fderiv_sw L k, ?_, mul_ne_zero (by norm_num) Real.pi_ne_zero⟩
  intro x j
  rw [fderiv_cw, neg_mul, neg_mul, mul_neg]

theorem cw_pair (L : Lattice d) (k : Fin d → ℤ) :
    WavePair L k (cw L k) (sw L k) (-(2 * Real.pi)) :=
  (sw_pair L k).flip

theorem waveVector_ne (L : Lattice d) (hk : k ≠ 0) : waveVector L k ≠ 0 := by
  obtain ⟨r,hr,h⟩ := waveVector_lower L
  intro he
  have hzero := h k hk
  rw [he] at hzero
  exact (not_le.mpr hr) (by simpa using hzero)

theorem WavePair.mean_zero (h : WavePair L k u v a) (hk : k ≠ 0) :
    (∫ x, u x ∂periodMeasure L) = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (waveVector_ne L hk)
  have hi := integral_fderiv_periodic (h.smooth'.of_le (by simp)) h.per' (Pi.single j 1)
  simp only [h.deriv', integral_mul_const] at hi
  exact (mul_eq_zero.mp hi).resolve_right (mul_ne_zero (neg_ne_zero.mpr h.ne) hj)

theorem WavePair.weak_gradient_mode (h : WavePair c.lattice k u v a)
    {w : X d → X d} {G : X d → Array₂ d} (hg : weakGradient c w G) (i j : Fin d) :
    (∫ x, G x i j * u x ∂c.avg) =
      (-a * ∫ x, w x i * v x ∂c.avg) * waveVector c.lattice k j := by
  rw [hg.2.2.2.2 u h.smooth h.per i j]
  simp only [h.deriv, ← mul_assoc, integral_mul_const]
  ring

theorem wave_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : WavePair c.lattice k u v a) {f : X d → E} (hf : MemLp f 2 c.avg) :
    Integrable (fun x => u x • f x) c.avg :=
  memLp_one_iff_integrable.mp ((memLp_continuous c h.smooth.continuous).smul hf)

theorem WavePair.strain_mode (h : WavePair c.lattice k u v a)
    (hF : F ∈ strainJump (waveVector c.lattice k)) :
    strain c 0 (fun x => u x • F) := by
  obtain ⟨b,hb⟩ := hF
  let t := (-a)⁻¹ • b
  let w := fun x => v x • t
  have hs : ContDiff ℝ 1 w := (h.smooth'.of_le (by simp)).smul contDiff_const
  have hp : periodic c.lattice w := fun n x => congrArg (· • t) (h.per' n x)
  have he : (fun x => u x • F) = (fun x => (0 : V d) + sym (jac w x)) := by
    ext x ⟨i,j⟩
    rw [zero_add]
    change u x * F.val (i,j) = (jac w x i j + jac w x j i) / 2
    have hjac (l m : Fin d) : jac w x l m = u x * waveVector c.lattice k m * b l := by
      unfold jac w
      rw [fderiv_smul_const (h.smooth'.differentiable (by simp) x) t,
        ContinuousLinearMap.smulRight_apply,h.deriv']
      change u x * (-a * waveVector c.lattice k m) * ((-a)⁻¹ * b l) = _
      have ha := h.ne
      field_simp
    rw [hjac, hjac, hb]
    ring
  rw [he]
  exact strain_smooth c 0 hs hp

theorem WavePair.stress_mode (h : WavePair c.lattice k u v a) (hk : k ≠ 0)
    (hF : F ∈ (strainJump (waveVector c.lattice k))ᗮ) :
    stress c 0 (fun x => u x • F) := by
  have hs : ContDiff ℝ ∞ (fun x => u x • F) := h.smooth.smul contDiff_const
  refine stress_smooth c 0 hs (fun n x => congrArg (· • F) (h.per n x)) ?_ ?_
  · rw [integral_smul_const, show (∫ x, u x ∂c.avg) = 0 from h.mean_zero hk, zero_smul]
  · intro x i
    have he (j : Fin d) :
        fderiv ℝ (fun x => (u x • F).val (i,j)) x (Pi.single j 1) =
          (v x * a) * (F.val (i,j) * waveVector c.lattice k j) := by
      change fderiv ℝ (fun x => u x * F.val (i,j)) x _ = _
      rw [((h.smooth.differentiable (by simp) x).hasFDerivAt.mul_const _).fderiv,
        smul_apply, h.deriv, smul_eq_mul]
      ring
    simp only [he, ← Finset.mul_sum, (mem_orthogonal_strainJump _ _).mp hF i, mul_zero]

theorem WavePair.primal_mode (h : WavePair c.lattice k u v a) (hk : k ≠ 0)
    (hF : F ∈ jump p (waveVector c.lattice k)) :
    primal c p 0 (fun x => u x • F) := by
  cases p
  · exact h.strain_mode hF
  · exact h.stress_mode hk hF

theorem WavePair.orthogonal (h : WavePair c.lattice k u v a) (hk : k ≠ 0)
    (hz : primal c p.other F z) :
    (∫ x, u x • z x ∂c.avg) ∈ (jump p (waveVector c.lattice k))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro H hH
  have hw := work (h.primal_mode hk hH) hz
  rw [inner_zero_left] at hw
  rw [← integral_inner (wave_integrable h (primal_atMean hz).2.1), ← hw]
  apply integral_congr_ae
  filter_upwards with x
  exact (v_inner_smul_right _ _ _).trans (v_inner_smul_left _ _ _).symm

/-- Necessary symbol constraint in reciprocal lattice coordinates. -/
theorem mode_orthogonal (hz : primal c p.other F z) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ x, Real.cos (wave c.lattice k x) • z x ∂c.avg) ∈ (jump p (waveVector c.lattice k))ᗮ ∧
    (∫ x, Real.sin (wave c.lattice k x) • z x ∂c.avg) ∈ (jump p (waveVector c.lattice k))ᗮ :=
  ⟨(cw_pair c.lattice k).orthogonal hk hz, (sw_pair c.lattice k).orthogonal hk hz⟩

end Milton.P8
