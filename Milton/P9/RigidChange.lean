import Milton.P9.AffineWeak
import Milton.P8.Exterior

/-! Covariance of a porous exterior imposing a fixed stress subspace.
The finite interface stays finite for a bi-Lipschitz change, and the
centered recovery cost changes by a fixed operator norm factor. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds Milton.P8 MeasureTheory Set Filter
open scoped Matrix InnerProductSpace ENNReal

variable {d : ℕ} {A B : Mat d} {c c' : Cell d}
  {H : V d} {y : Field d} {K : Set (X d)}

def imageCell (e : Lattice d) (c : Cell d) (hc : IsClosed c.solid) : Cell d where
  lattice := c.lattice.trans e
  solid := e '' c.solid
  measurable := (e.toHomeomorph.isClosedMap _ hc).measurableSet.nullMeasurableSet
  repeats := by
    have he : (fun x => x ∈ e '' c.solid) = fun x => e.symm x ∈ c.solid := by
      funext x
      apply propext
      constructor
      · rintro ⟨u,hu,rfl⟩
        simpa only [e.symm_apply_apply]
      · exact fun hx => ⟨_,hx,e.apply_symm_apply _⟩
    rw [he]
    exact periodic_trans e c.repeats id

theorem imageCell_finite (e : Lattice d) (hf : finiteInterface c) :
    finiteInterface (imageCell e c hf.1) := by
  refine ⟨e.toHomeomorph.isClosedMap _ hf.1,?_⟩
  let T := frontier c.solid ∩ c.lattice '' closedCube d
  have hfront : e '' frontier c.solid = frontier (e '' c.solid) :=
    e.toHomeomorph.image_frontier _
  have he : (imageCell e c hf.1).lattice '' closedCube d = e '' (c.lattice '' closedCube d) := by
    rw [image_image]
    rfl
  change Measure.hausdorffMeasure ((d : ℝ) - 1)
    (frontier (e '' c.solid) ∩ (imageCell e c hf.1).lattice '' closedCube d) < ⊤
  rw [he,← hfront,← image_inter e.injective]
  by_cases hd : d = 0
  · subst d
    have hid : ⇑e = id := funext fun _ => Subsingleton.elim _ _
    rw [hid, image_id]
    exact hf.2
  have ha : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
  exact (e.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le ha T).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.coe_ne_top) hf.2)

theorem dual_void_push (hab : A*B = 1) (he : c'.lattice = c.lattice.trans (physical hab))
    (hs : c'.solid = physical hab '' c.solid) (hy : dual c .void H y) :
    dual c' .void (pullback Aᵀ H) (pushStress hab y) := by
  refine ⟨stress_push hab he hy.1,?_⟩
  rw [Cell.avg,he,ae_trans]
  filter_upwards [hy.2] with x hx
  intro hn
  have hn' : x ∉ c.solid := fun h => hn (hs.symm ▸ mem_image_of_mem _ h)
  rw [pushStress_apply,hx hn',pull_zero]

theorem dual_void_back (hab : A*B = 1) (he : c'.lattice = c.lattice.trans (physical hab))
    (hs : c'.solid = physical hab '' c.solid) (hy : dual c' .void H y) :
    dual c .void (pullback Bᵀ H) (pushStress (mul_eq_one_comm.mp hab) y) := by
  refine dual_void_push (mul_eq_one_comm.mp hab) ?_ ?_ hy
  · rw [physical_flip hab,he]
    exact ContinuousLinearEquiv.ext <| funext fun x =>
      ((physical hab).symm_apply_apply (c.lattice x)).symm
  · rw [physical_flip hab,hs,image_image]
    simp

theorem pushStress_norm (hab : A*B = 1) (L : Lattice d)
    (hy : MemLp y 2 (periodMeasure L)) (H : V d) :
    (∫ x, ‖pushStress hab y x - pullback Aᵀ H‖ ^ 2 ∂periodMeasure (L.trans (physical hab))) ≤
      ‖pullCLM Aᵀ‖ ^ 2 * ∫ x, ‖y x - H‖ ^ 2 ∂periodMeasure L := by
  rw [integral_trans,← integral_const_mul]
  simp only [pushStress_apply,← pull_sub]
  let : IsProbabilityMeasure (periodMeasure L) :=
    avg_probability ⟨L,univ,MeasurableSet.univ.nullMeasurableSet,fun _ _ => rfl⟩
  have hm : MemLp (fun x => y x - H) 2 (periodMeasure L) := hy.sub (memLp_const H)
  have hn : Integrable (fun x => ‖y x - H‖ ^ 2) (periodMeasure L) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using hm) (by decide)
  have hp : MemLp (fun x => pullback Aᵀ (y x - H)) 2 (periodMeasure L) :=
    hm.continuousLinearMap_comp (pullCLM Aᵀ)
  have hq : Integrable (fun x => ‖pullback Aᵀ (y x - H)‖ ^ 2) (periodMeasure L) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using hp) (by decide)
  apply integral_mono hq (hn.const_mul _)
  intro x
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (pull_norm Aᵀ (y x - H)) 2

theorem exterior_pull (hab : A*B = 1) {R R' : Submodule ℝ (V d)}
    (hs : ∀ H, H ∈ R ↔ pullback Bᵀ H ∈ R')
    (h : ExteriorAvailable .void R') : ExteriorAvailable .void R := by
  intro ε hε
  let C := ‖pullCLM Aᵀ‖^2 * ‖pullCLM Bᵀ‖^2
  have hc : 0 ≤ C := by unfold C; positivity
  let δ := ε / (1+C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ * (1+C) = ε := div_mul_cancel₀ _ (by positivity)
  have hδε : δ ≤ ε := by nlinarith only [hδ',mul_nonneg hδ.le hc]
  have hdc : δ * C ≤ ε := by linarith only [hδ',hδ]
  obtain ⟨c,K,hc'⟩ := h δ hδ
  let e := physical hab
  have hf := hc'.finite rfl
  let c' := imageCell e c hf.1
  have he : c'.lattice = c.lattice.trans (physical hab) := rfl
  have ht : c'.solid = physical hab '' c.solid := rfl
  refine ⟨c',e '' K, e.isOpenMap _ hc'.openK,?_,image_mono hc'.solid,?_,
    fun _ => imageCell_finite e hf,?_,?_⟩
  · rw [he,open_trans]
    exact image_mono hc'.inside
  · change 1 - ε ≤ (periodMeasure (c.lattice.trans e)).real (e '' K)
    rw [real_trans]
    exact (sub_le_sub_left hδε _).trans hc'.large
  · intro H y hy
    exact (hs H).mpr (hc'.forced _ _ (dual_void_back hab he ht hy))
  · intro H hH
    obtain ⟨y,hy,hK,hn⟩ := hc'.recovery _ ((hs H).mp hH)
    have hcancel : pullback Aᵀ (pullback Bᵀ H) = H := by
      rw [← pullback_mul,transpose_inverse hab,pullback_one]
    refine ⟨pushStress hab y,?_,?_,?_⟩
    · simpa only [hcancel] using dual_void_push hab he ht hy
    · rw [Cell.avg,he,ae_trans]
      filter_upwards [hK] with x hx
      intro hx'
      have hxK : x ∈ K := by
        obtain ⟨u,hu,heq⟩ := hx'
        exact e.injective heq ▸ hu
      rw [pushStress_apply,hx hxK,hcancel]
    · have hnorm := pushStress_norm hab c.lattice (primal_atMean hy.1).2.1 (pullback Bᵀ H)
      rw [hcancel] at hnorm
      apply hnorm.trans
      have hH' : ‖pullback Bᵀ H‖^2 ≤ ‖pullCLM Bᵀ‖^2 * ‖H‖^2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (pull_norm Bᵀ H) 2
      calc
        _ ≤ ‖pullCLM Aᵀ‖^2 * (δ * (‖pullCLM Bᵀ‖^2 * ‖H‖^2)) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hH' hδ.le)) (sq_nonneg _)
        _ = δ * C * ‖H‖^2 := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdc (sq_nonneg _)

end Milton.P9
