import Milton.P8.Projection
import Milton.P8.Dual

/-!
Recovering a supported dual test from the orthogonal projection.
The only differential issue is the identification of its constraint,
equilibrium in the void problem and compatibility in the rigid problem.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}
variable {A D R : Tensor d}

/-- A whole-period characterization, independent of the solid set. -/
def dualCharacterization (c : Cell d) (p : Phase) : Prop :=
  ∀ {H : V d} {y : Field d}, atMean c H y →
    (∀ z, primal c p 0 z → (∫ x, ⟪z x,y x⟫_ℝ ∂c.avg) = 0) →
    primal c p.other H y

theorem strain_of_gradient {w : X d → X d} {G : X d → Array₂ d} (h : weakGradient c w G) :
    strain c 0 (fun x => sym (G x)) := by
  refine ⟨⟨fun n x => congrArg sym (h.2.1 n x),memLp_sym h.2.2.2.1,?_⟩,w,G,h,?_⟩
  · change (∫ x, symMap d (G x) ∂c.avg) = 0
    rw [(symMap d).integral_comp_comm (h.2.2.2.1.integrable (by norm_num)),
      weakGradient_mean h, map_zero]
  · simp

theorem dualCharacterization_void (c : Cell d) : dualCharacterization c .void := by
  intro H y hy hp
  exact ⟨hy, fun w G h => hp _ (strain_of_gradient h)⟩

theorem root_dual_quad (hD : pd D) (hR : root D R) (v : V d) :
    quad D.inverse (R v) = ⟪v,v⟫_ℝ := by
  obtain ⟨u,rfl⟩ := (pd_bijective hR.1).2 v
  unfold quad
  rw [← hR.1.1 u (R u), hR.2, inverse_apply hD, real_inner_comm]

theorem projected_field (R : Tensor d) (c : Cell d) (b : Full c) :
    ∃ y : Field d, periodic c.lattice y ∧ MemLp y 2 c.avg ∧
      (∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0) ∧
      y =ᵐ[c.avg] c.solid.indicator (fun x => R (b x)) := by
  obtain ⟨y,hp,hy⟩ :=
    periodic_representative c (c.solid.indicator (fun x => R (b x)))
  refine ⟨y,hp,(memLp_congr_ae hy).mpr (MemLp.indicator c.measurable
    (memLp_clm (Lp.memLp b) R)),?_,hy⟩
  filter_upwards [hy] with x hx h
  rw [hx, indicator_of_notMem h]

theorem projected_cost (hD : pd D) (hR : root D R) (b : Full c)
    (hy : y =ᵐ[c.avg] c.solid.indicator (fun x => R (b x))) :
    energy c D.inverse y ≤ ‖b‖ ^ 2 := by
  have hm := Lp.memLp b
  have hi := integrable_inner hm hm
  calc
    _ = ∫ x in c.solid, ⟪b x,b x⟫_ℝ ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem₀ c.measurable] with x hx hs
      rw [hx, indicator_of_mem hs, root_dual_quad hD hR]
    _ ≤ ∫ x, ⟪b x,b x⟫_ℝ ∂c.avg :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => real_inner_self_nonneg)
    _ = _ := by
      rw [← L2.inner_def]
      exact real_inner_self_eq_norm_sq b

theorem projected_pair (hR : root D R) (b : Full c)
    (hy : y =ᵐ[c.avg] c.solid.indicator (fun x => R (b x))) (hz : MemLp z 2 c.avg) :
    (∫ x, ⟪z x,y x⟫_ℝ ∂c.avg) = ⟪weighted R z hz,b⟫_ℝ := by
  rw [weighted_pair hR]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx]

theorem dual_exists_of_characterization (hD : pd D) (hA : response c p D A)
    (hchar : dualCharacterization c p) (F : V d) :
    ∃ y, dual c p (A F) y ∧ energy c D.inverse y = quad A F := by
  obtain ⟨R,hR⟩ := root_exists hD
  obtain ⟨B,hc,hp⟩ := projection_response c p hR
  have ha : A = B :=
    tensor_ext hA.1 hc.1 fun H => (hA.2 H).unique (hc.2 H)
  obtain ⟨b,ho,hq,hb⟩ := hp F
  obtain ⟨y,hp,hm,hs,hy⟩ := projected_field R c b
  have hmean : (∫ x, y x ∂c.avg) = A F := by
    apply ext_inner_left ℝ
    intro H
    rw [ha, hb, ← integral_inner (hm.integrable (by norm_num))]
    exact projected_pair hR b hy (memLp_const H)
  have hdual : dual c p (A F) y := by
    refine ⟨hchar ⟨hp,hm,hmean⟩ ?_,hs⟩
    intro z hz
    rw [projected_pair hR b hy (primal_atMean hz).2.1]
    exact ho _ ⟨_, hz,rfl⟩
  refine ⟨y,hdual,le_antisymm ?_ ?_⟩
  · rw [ha,← hq]
    exact projected_cost hD hR b hy
  · have h := dual_bound hD hA hdual F
    unfold quad at h ⊢
    linarith

theorem dual_exists_void (hD : pd D) (hA : response c .void D A) (F : V d) :
    ∃ y, dual c .void (A F) y ∧ energy c D.inverse y = quad A F :=
  dual_exists_of_characterization hD hA (dualCharacterization_void c) F

end Milton.P8
