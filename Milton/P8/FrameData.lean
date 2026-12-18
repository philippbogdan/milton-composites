import Milton.P8.PorousFrame
import Milton.P8.ContactRelease
import Milton.P8.Packing
import Milton.P8.Endpoints
import Milton.P8.Convergence

/-! Both limiting phases give the same estimates after an arbitrary
refilling of the open part of the frame. No regularity of the refilling
is required for the small-energy estimate. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace

variable {d : ℕ} {D A : Tensor d} {c c' : Cell d} {p : Phase}
  {R : Submodule ℝ (V d)} {e H : V d} {ε : ℝ} {U K : Set (X d)}

structure FrameData (p : Phase) (R : Submodule ℝ (V d)) (ε : ℝ)
    (c : Cell d) (K : Set (X d)) : Prop where
  regular : c.avg (frontier c.solid) = 0
  openK : IsOpen K
  inside : K ⊆ openPeriod c.lattice
  solid : K ⊆ c.solid
  large : 1 - ε ≤ c.avg.real K
  release : ∀ {c' : Cell d} {D A : Tensor d},
    c'.lattice = c.lattice → c'.solid ⊆ c.solid → pd D → response c' p D A →
    ∀ F ∈ Rᗮ, quad A F ≤ ε * (‖D‖ * ‖F‖ ^ 2)
  recovery : ∀ H ∈ R, ∃ y, dual c p H y ∧
    (∀ᵐ x ∂c.avg, x ∈ K → y x = H) ∧
    (∫ x, ‖y x - H‖ ^ 2 ∂c.avg) ≤ ε * ‖H‖ ^ 2

theorem integrable_sq_norm {z : Field d} (hz : MemLp z 2 c.avg) :
    Integrable (fun x => ‖z x‖ ^ 2) c.avg := by
  exact MemLp.integrable_norm_pow (p := 2) (by simpa using hz) (by decide)

theorem integral_quad_le_norm {z : Field d} (D : Tensor d) (hz : MemLp z 2 c.avg) :
    (∫ x, quad D (z x) ∂c.avg) ≤ ‖D‖ * ∫ x, ‖z x‖ ^ 2 ∂c.avg := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_quad D hz) ((integrable_sq_norm hz).const_mul _)
    (fun x => (le_abs_self _).trans (abs_quad_le_norm _ _))

theorem energy_centered {y : Field d} (hD : selfAdj D) (hy : dual c p H y) :
    energy c D y = quad D H + ∫ x, quad D (y x - H) ∂c.avg := by
  have hm := (primal_atMean hy.1).2.1
  have hi := integrable_inner hm (memLp_const (D H))
  have hq := integrable_quad D hm
  have hw : (∫ x, ⟪y x,D H⟫_ℝ ∂c.avg) = quad D H :=
    work hy.1 (primal_const c p.other.other (D H))
  unfold energy
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · simp only [quad_sub_vec hD]
    have hiq : Integrable (fun x => quad D (y x) - 2 * ⟪y x,D H⟫_ℝ) c.avg :=
      hq.sub (hi.const_mul 2)
    rw [integral_add hiq (integrable_const _),
      integral_sub hq (hi.const_mul 2), integral_const_mul, hw]
    simp
    ring
  · filter_upwards [hy.2] with x hx using fun hn => by rw [hx hn, quad_at_zero]

theorem energy_recovery {y : Field d} (hD : selfAdj D) (hy : dual c p H y)
    (hb : (∫ x, ‖y x - H‖ ^ 2 ∂c.avg) ≤ ε * ‖H‖ ^ 2) :
    energy c D y ≤ quad D H + ε * (‖D‖ * ‖H‖ ^ 2) := by
  rw [energy_centered hD hy]
  gcongr
  have hm := (primal_atMean hy.1).2.1.sub (memLp_const H)
  calc
    _ ≤ ‖D‖ * ∫ x, ‖y x - H‖ ^ 2 ∂c.avg := integral_quad_le_norm D hm
    _ ≤ ‖D‖ * (ε * ‖H‖ ^ 2) := mul_le_mul_of_nonneg_left hb (norm_nonneg D)
    _ = _ := by ring

theorem PorousFrame.release_bound (h : PorousFrame e ε c K)
    (hL : c'.lattice = c.lattice) (hs : c'.solid ⊆ c.solid) (hD : pd D)
    (hA : response c' .void D A) : quad A e ≤ ε * ‖D‖ := by
  obtain ⟨z,hz,_,he⟩ := h.release
  have hz' : primal c' .void e z := by
    simpa only [primal, strain, weakGradient, atMean, Cell.avg, hL] using hz
  have hm := (primal_atMean (show primal c .void e z from hz)).2.1
  have hsub : c'.solid ≤ᵐ[c.avg] c.solid := Eventually.of_forall fun _ hx => hs hx
  calc
    _ ≤ energy c' D z := (hA.2 e).1 ⟨z,hz',rfl⟩
    _ = ∫ x in c'.solid, quad D (z x) ∂c.avg := by simp only [energy, Cell.avg, hL]
    _ ≤ energy c D z := setIntegral_mono_set (integrable_quad D hm).integrableOn
      (Eventually.of_forall fun _ => (pd_psd hD).2 _) hsub
    _ ≤ ∫ x in c.solid, ‖D‖ * ‖z x‖ ^ 2 ∂c.avg :=
      integral_mono (integrable_quad D hm).integrableOn
        ((integrable_sq_norm hm).const_mul _).integrableOn
        (fun x => (le_abs_self _).trans (abs_quad_le_norm _ _))
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left he (norm_nonneg D)

theorem PorousFrame.data (h : PorousFrame e ε c K) (he : ‖e‖ = 1) :
    FrameData .void (Submodule.span ℝ {e})ᗮ ε c K := by
  refine ⟨h.regular, h.openK, h.inside, h.solid, h.large, ?_,
    fun H hH => h.recovery H (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hH)⟩
  intro c' D A hL hs hD hA F hF
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hF
  obtain ⟨t,rfl⟩ := hF
  rw [quad_smul_vec, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hb := h.release_bound hL hs hD hA
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

theorem Contact.data (h : Contact R ε c U) (hε : 0 < ε) :
    FrameData .rigid R ε c (openPeriod c.lattice \ U) := by
  refine ⟨h.regular, (isOpen_openPeriod _).sdiff h.closedU, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact by_contra fun hn => hx.2 (interior_subset (h.contains hn))
  · have hs : openPeriod c.lattice ⊆ (openPeriod c.lattice \ U) ∪ U := by
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inr hu
      · exact Or.inl ⟨hx,hu⟩
    have hm := (measureReal_mono (μ := c.avg) hs).trans (measureReal_union_le _ _)
    have hone : c.avg.real (openPeriod c.lattice) = 1 := openPeriod_mass _
    linarith only [hm, hone, h.small]
  · intro c' D A hL hs hD hA F hF
    have hz := h.annihilates hL (Eventually.of_forall fun _ hx => hs hx) hD hA hF
    rw [quad, hz, inner_zero_right]
    positivity
  · intro H hH
    obtain ⟨y,hy,hyU,he⟩ := h.recovery H hH
    exact ⟨y,hy,Eventually.of_forall (fun x hx => hyU x hx.2),he⟩

end Milton.P8
