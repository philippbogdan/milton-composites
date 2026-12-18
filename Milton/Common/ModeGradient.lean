import Milton.Common.RealModes
import Mathlib.Tactic.FinCases

/-!
Real Fourier tests for the two constraints in planar transport. The
coefficient of a gradient is parallel to its frequency. The coefficient
of a solenoidal current is perpendicular to its frequency.
-/
noncomputable section
namespace Milton.Transport
open Filter MeasureTheory UnitAddTorus Topology
open scoped InnerProductSpace

variable {d : ℕ}

def takeReal : CH d →L[ℝ] H d := Complex.reCLM.compLpL 2 volume

theorem coeFn_takeReal (f : CH d) : ∀ᵐ x : T d, takeReal f x = (f x).re :=
  Complex.reCLM.coeFn_compLp f

theorem takeReal_complexify (f : H d) : takeReal (complexify f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_takeReal (complexify f), coeFn_complexify f] with x h h'
  rw [h,h',Complex.ofReal_re]

def realTerm (f : H d) (k : Fin d → ℤ) : H d :=
  ⟪f, mode k false⟫_ℝ • mode k false + ⟪f, mode k true⟫_ℝ • mode k true

theorem realTerm_eq (f : H d) (k : Fin d → ℤ) :
    realTerm f k =
      takeReal ((mFourierBasis.repr (complexify f) k) • mFourierBasis k) := by
  rw [HilbertBasis.repr_apply_apply, basis_complexify_inner]
  let u := ⟪f,mode k false⟫_ℝ
  let v := ⟪f,mode k true⟫_ℝ
  let z : ℂ := (u:ℂ) - (v:ℂ)*Complex.I
  change u • mode k false + v • mode k true = takeReal (z • mFourierBasis k)
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (u • mode k false) (v • mode k true),
    Lp.coeFn_smul u (mode k false), Lp.coeFn_smul v (mode k true),
    coeFn_takeReal (z • mFourierBasis k), Lp.coeFn_smul z (mFourierBasis k),
    coeFn_mode k false, coeFn_mode k true, coeFn_basis k]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,h₄,h₅,h₆,h₇,h₈,smul_eq_mul]
  simp [z,Complex.mul_re]

theorem hasSum_realTerm (f : H d) : HasSum (realTerm f) f := by
  have h := takeReal.hasSum (mFourierBasis.hasSum_repr (complexify f))
  rw [takeReal_complexify] at h
  exact h.congr_fun (realTerm_eq f)

theorem partials_realTerm (e : Fin d → H d) :
    Tendsto (fun s : Finset (Fin d → ℤ) => ∑ k ∈ s, fun i => realTerm (e i) k)
      atTop (𝓝 e) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Finset.sum_apply] using (show
    Tendsto (fun s : Finset (Fin d → ℤ) => ∑ k ∈ s, realTerm (e i) k)
      atTop (𝓝 (e i)) from hasSum_realTerm (e i))

private theorem mode_mem {e : Fin 2 → H 2} (k : Fin 2 → ℤ) (b : Bool)
    (hz : ∀ i b, ⟪e i,mode 0 b⟫_ℝ = 0)
    (hc : (k 0 : ℝ)*⟪e 1,mode k b⟫_ℝ = (k 1 : ℝ)*⟪e 0,mode k b⟫_ℝ) :
    (fun i => ⟪e i,mode k b⟫_ℝ • mode k b) ∈ G 2 := by
  by_cases h : k = 0
  · subst k
    simp only [hz, zero_smul]
    exact (G 2).zero_mem
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hn : (k j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have he : (fun i => ⟪e i,mode k b⟫_ℝ • mode k b) =
      (⟪e j,mode k b⟫_ℝ / (k j : ℝ)) • (fun i => (k i : ℝ) • mode k b) := by
    funext i
    rw [Pi.smul_apply, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    fin_cases i <;> fin_cases j <;> norm_num <;> linarith only [hc]
  rw [he]
  exact (G 2).smul_mem _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨k,b,rfl⟩))

theorem mode_gradient {e : Fin 2 → H 2}
    (hz : ∀ i b, ⟪e i,mode 0 b⟫_ℝ = 0)
    (hc : ∀ (k : Fin 2 → ℤ) b,
      (k 0 : ℝ)*⟪e 1,mode k b⟫_ℝ = (k 1 : ℝ)*⟪e 0,mode k b⟫_ℝ) :
    e ∈ G 2 := by
  have hg : IsClosed (↑(G 2) : Set (Fin 2 → H 2)) := Submodule.isClosed_topologicalClosure _
  apply hg.mem_of_tendsto (partials_realTerm e)
  exact Eventually.of_forall (fun s => (G 2).sum_mem (fun k _ =>
    (G 2).add_mem (mode_mem k false hz (hc k false)) (mode_mem k true hz (hc k true))))

theorem mode_solenoidal {e : Fin 2 → H 2}
    (hc : ∀ (k : Fin 2 → ℤ) b,
      (k 0 : ℝ)*⟪e 0,mode k b⟫_ℝ + (k 1 : ℝ)*⟪e 1,mode k b⟫_ℝ = 0)
    (g : Fin 2 → H 2) (hg : g ∈ G 2) :
    ⟪e 0,g 0⟫_ℝ + ⟪e 1,g 1⟫_ℝ = 0 := by
  let P : (Fin 2 → H 2) → Prop := fun a => ⟪e 0,a 0⟫_ℝ + ⟪e 1,a 1⟫_ℝ = 0
  have hclosed : IsClosed {x | P x} := by
    have h (i : Fin 2) : Continuous (fun a : Fin 2 → H 2 => ⟪e i,a i⟫_ℝ) :=
      continuous_const.inner (continuous_apply i)
    exact isClosed_eq (h 0 |>.add (h 1)) continuous_const
  refine closure_minimal ?_ hclosed hg
  intro v hv
  refine Submodule.span_induction (p := fun u _ => P u) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k,b,rfl⟩
    simp only [P,real_inner_smul_right,hc]
  · simp [P]
  · intro u v _ _ hu hv
    simp only [P,Pi.add_apply,inner_add_right] at *
    linarith only [hu,hv]
  · intro c v _ hv
    simp only [P,Pi.smul_apply,real_inner_smul_right,← mul_add,hv,mul_zero]

end Milton.Transport
