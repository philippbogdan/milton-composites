import Milton.P8.Work
import Milton.P8.Hilbert
import Milton.P8.Representative
import Milton.P8.Root

/-!
The whole-period L² projection for each phase. The trial space is
normalized on the solid only. Its closure is used for the numerical
infimum, without requiring any extension of a solid minimizer.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}
variable {A D R : Tensor d}

abbrev Full (c : Cell d) := Lp (V d) 2 c.avg

def weighted (R : Tensor d) (z : Field d) (hz : MemLp z 2 c.avg) : Full c :=
  MemLp.toLp _ (MemLp.indicator c.measurable (memLp_clm hz R))

theorem weighted_ae (R : Tensor d) (hz : MemLp z 2 c.avg) :
    ⇑(weighted R z hz) =ᵐ[c.avg] c.solid.indicator (fun x => R (z x)) :=
  MemLp.coeFn_toLp _

theorem weighted_add (R : Tensor d) (hz : MemLp z 2 c.avg) (hy : MemLp y 2 c.avg) :
    weighted R (z+y) (hz.add hy) = weighted R z hz + weighted R y hy := by
  apply Lp.ext
  filter_upwards [weighted_ae R (hz.add hy), Lp.coeFn_add (weighted R z hz) (weighted R y hy),
    weighted_ae R hz, weighted_ae R hy] with x h h' h1 h2
  rw [h, h', Pi.add_apply, h1, h2]
  by_cases hx : x ∈ c.solid <;> simp [hx]

theorem weighted_smul (R : Tensor d) (hz : MemLp z 2 c.avg) (a : ℝ) :
    weighted R (a • z) (hz.const_smul a) = a • weighted R z hz := by
  apply Lp.ext
  filter_upwards [weighted_ae R (hz.const_smul a), Lp.coeFn_smul a (weighted R z hz),
    weighted_ae R hz] with x h h' h1
  rw [h, h', Pi.smul_apply, h1]
  by_cases hx : x ∈ c.solid <;> simp [hx]

theorem weighted_norm_sq (hR : root D R) (hz : MemLp z 2 c.avg) :
    ‖weighted R z hz‖ ^ 2 = energy c D z := by
  erw [← real_inner_self_eq_norm_sq (weighted R z hz), L2.inner_def, energy,
    ← integral_indicator₀ (μ := c.avg) c.measurable]
  apply integral_congr_ae
  filter_upwards [weighted_ae R hz] with x h
  rw [h]
  by_cases hx : x ∈ c.solid
  · rw [indicator_of_mem hx, indicator_of_mem hx, quad, ← hR.1.1 (z x) (R (z x)), hR.2]
  · simp [hx]

theorem weighted_pair (hR : root D R) (hz : MemLp z 2 c.avg) (b : Full c) :
    ⟪weighted R z hz,b⟫_ℝ =
      ∫ x, ⟪z x,c.solid.indicator (fun x => R (b x)) x⟫_ℝ ∂c.avg := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weighted_ae R hz] with x h
  rw [h]
  by_cases hx : x ∈ c.solid
  · rw [indicator_of_mem hx, indicator_of_mem hx, hR.1.1 (z x) (b x)]
  · simp [hx]

/-- The actual fluctuations, before taking the Hilbert closure. -/
def corrections (c : Cell d) (p : Phase) (R : Tensor d) : Submodule ℝ (Full c) where
  carrier := {u | ∃ (z : Field d) (hz : primal c p 0 z),
    u = weighted R z (primal_atMean hz).2.1}
  zero_mem' := by
    refine ⟨_, primal_const c p 0, ?_⟩
    apply Lp.ext
    filter_upwards [weighted_ae R (primal_atMean (primal_const c p 0)).2.1,
      Lp.coeFn_zero (V d) 2 c.avg] with x hx h
    simp [hx]
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨z+y, by simpa using primal_add hz hy, ?_⟩
    exact (weighted_add R (primal_atMean hz).2.1 (primal_atMean hy).2.1).symm
  smul_mem' := by
    rintro a _ ⟨z,hz,rfl⟩
    refine ⟨a • z, by simpa using primal_smul hz a, ?_⟩
    exact (weighted_smul R (primal_atMean hz).2.1 a).symm

def constantLoad (c : Cell d) (R : Tensor d) : V d →L[ℝ] Full c :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => weighted R (fun _ => F) (memLp_const F)
    map_add' := fun F H => weighted_add R (memLp_const F) (memLp_const H)
    map_smul' := fun a F => weighted_smul R (memLp_const F) a }

theorem costs_eq (c : Cell d) (p : Phase) (hR : root D R) (F : V d) :
    {r : ℝ | ∃ z, primal c p F z ∧ r = energy c D z} =
      {r | ∃ u ∈ corrections c p R, r = ‖constantLoad c R F + u‖ ^ 2} := by
  ext r
  constructor
  · rintro ⟨z,hz,rfl⟩
    let z₀ := fun _ : X d => F
    have h : primal c p 0 (z-z₀) := by simpa using primal_sub hz (primal_const c p F)
    have hm := (primal_atMean h).2.1
    refine ⟨weighted R (z-z₀) hm, ⟨_, h, rfl⟩, ?_⟩
    change _ = ‖weighted R z₀ (memLp_const F) + weighted R (z-z₀) hm‖ ^ 2
    erw [← weighted_add, weighted_norm_sq hR, add_sub_cancel]
  · rintro ⟨u,⟨z,hz,rfl⟩,rfl⟩
    let z₀ := fun _ : X d => F
    have hm := (primal_atMean hz).2.1
    refine ⟨z₀ + z, by simpa using primal_add (primal_const c p F) hz, ?_⟩
    change ‖weighted R z₀ (memLp_const F) + weighted R z hm‖ ^ 2 = _
    erw [← weighted_add, weighted_norm_sq hR]


/-- The squared-norm infimum and an orthogonal representative of every
response column are supplied by the same projection. -/
theorem projected_solution {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (T : U →L[ℝ] E) (W : Submodule ℝ E) :
    ∃ A : U →L[ℝ] U, (∀ F H, ⟪F,A H⟫_ℝ = ⟪A F,H⟫_ℝ) ∧
      ∀ F, IsGLB {r : ℝ | ∃ w ∈ W, r = ‖T F + w‖ ^ 2} ⟪F,A F⟫_ℝ ∧
        ∃ b : E, (∀ w ∈ W, ⟪w,b⟫_ℝ = 0) ∧ ‖b‖^2 = ⟪F,A F⟫_ℝ ∧
          ∀ H, ⟪H,A F⟫_ℝ = ⟪T H,b⟫_ℝ := by
  let B := Wᗮ.starProjection.comp T
  refine ⟨(ContinuousLinearMap.adjoint B).comp B, ?_, ?_⟩
  · intro F H
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
  intro F
  have hb : B F ∈ Wᗮ := Wᗮ.starProjection_apply_mem (T F)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  refine ⟨projection_glb W (T F), B F, (W.mem_orthogonal _).mp hb, rfl, ?_⟩
  intro H
  have hm : T H - B H ∈ Wᗮᗮ := Submodule.sub_starProjection_mem_orthogonal (T H)
  have ho := (Wᗮ.mem_orthogonal' _).mp hm _ hb
  rw [inner_sub_left, sub_eq_zero] at ho
  exact ho.symm

theorem projection_response (c : Cell d) (p : Phase) (hR : root D R) :
    ∃ A, response c p D A ∧ ∀ F, ∃ b : Full c,
      (∀ w ∈ corrections c p R, ⟪w,b⟫_ℝ = 0) ∧ ‖b‖^2 = quad A F ∧
      ∀ H, ⟪H,A F⟫_ℝ = ⟪constantLoad c R H,b⟫_ℝ := by
  obtain ⟨A,hA,h⟩ := projected_solution (E := ↥(Full c)) (U := V d)
    (constantLoad c R) (corrections c p R)
  refine ⟨A, ⟨hA, ?_⟩, fun F => (h F).2⟩
  intro F
  rw [costs_eq c p hR]
  exact (h F).1

/-- Every measurable cell, including singular cells, admits a response
on all loadings, without a hypothesis of a minimizing primal field. -/
theorem response_exists (c : Cell d) (p : Phase) (hD : pd D) :
    ∃ A, response c p D A := by
  obtain ⟨R,hR⟩ := root_exists hD
  obtain ⟨A,hA,_⟩ := projection_response c p hR
  exact ⟨A,hA⟩

end Milton.P8
