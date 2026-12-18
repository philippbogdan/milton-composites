import Milton.Common.Periodic.Scalar
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Real scalar trigonometric polynomials, with the constant mode
included. Their density in L² follows from the real Parseval identity. -/

noncomputable section
namespace Milton.Bounds

open UnitAddTorus MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ}

def trigs (d : ℕ) : Submodule ℝ (T d → ℝ) :=
  Submodule.span ℝ {f | ∃ (k : Frequency d) (b : Bool), f = mode k b}

theorem trig_single (k : Frequency d) (b : Bool) : mode k b ∈ trigs d :=
  Submodule.subset_span ⟨k,b,rfl⟩

theorem trig_induction {P : (T d → ℝ) → Prop} {v : T d → ℝ} (hv : v ∈ trigs d)
    (hs : ∀ k b, P (mode k b)) (h₀ : P 0)
    (ha : ∀ f g, f ∈ trigs d → g ∈ trigs d → P f → P g → P (f+g))
    (hm : ∀ (r : ℝ) f, f ∈ trigs d → P f → P (r • f)) :
    P v := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h₀ ha hm hv
  rintro _ ⟨k,b,rfl⟩
  exact hs k b

theorem trig_continuous {f : T d → ℝ} (hf : f ∈ trigs d) : Continuous f := by
  apply trig_induction hf mode_continuous continuous_zero
  · exact fun _ _ _ _ h₁ h₂ => h₁.add h₂
  · exact fun _ _ _ h => continuous_const.smul h

theorem trig_memLp {f : T d → ℝ} (hf : f ∈ trigs d) : MemLp f 2 volume :=
  (trig_continuous hf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private abbrev RH (d : ℕ) : Type := ↥(Lp ℝ 2 (volume : Measure (T d)))

private def trigSubmodule (d : ℕ) : Submodule ℝ (RH d) where
  carrier := {x | ∃ v ∈ trigs d, ⇑x =ᵐ[volume] v}
  zero_mem' := ⟨0, (trigs d).zero_mem, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro x y ⟨v,hv,hx⟩ ⟨w,hw,hy⟩
    exact ⟨v+w, (trigs d).add_mem hv hw, (Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro c x ⟨v,hv,hx⟩
    refine ⟨c • v, (trigs d).smul_mem c hv, (Lp.coeFn_smul c x).trans ?_⟩
    filter_upwards [hx] with t ht
    simp only [Pi.smul_apply, ht]

private theorem trigSubmodule_dense (d : ℕ) :
    (trigSubmodule d).topologicalClosure = ⊤ := by
  have he : (trigSubmodule d)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hu := Lp.memLp z
    apply Lp.ext
    refine Filter.EventuallyEq.trans (mode_complete hu ?_) (Lp.coeFn_zero ..).symm
    intro k b
    have hm := trig_memLp (trig_single k b)
    have hf := (Submodule.mem_orthogonal _ _).mp hz (hm.toLp (mode k b))
      ⟨_,trig_single k b,hm.coeFn_toLp⟩
    rw [L2.inner_def] at hf
    refine Eq.trans (integral_congr_ae ?_) hf
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply]
    simp [mul_comm]
  rw [← Submodule.orthogonal_orthogonal_eq_closure, he]
  apply eq_top_iff.mpr
  intro x _
  rw [Submodule.mem_orthogonal]
  simp

theorem trig_approx {u : T d → ℝ} (hu : MemLp u 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ trigs d, (∫ x, (u x - f x)^2) < δ := by
  have hu' : hu.toLp u ∈ closure (trigSubmodule d : Set (RH d)) := by
    change hu.toLp u ∈ (trigSubmodule d).topologicalClosure
    rw [trigSubmodule_dense]
    exact Submodule.mem_top
  obtain ⟨z,⟨f,hf,hz⟩,hd⟩ := Metric.mem_closure_iff.mp hu' _ (Real.sqrt_pos.mpr hδ)
  refine ⟨f,hf,?_⟩
  rw [dist_eq_norm] at hd
  have he : ‖hu.toLp u - z‖^2 = ∫ x, (u x - f x)^2 := by
    rw [← real_inner_self_eq_norm_sq (hu.toLp u - z), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hu.toLp u) z, hu.coeFn_toLp, hz] with t h₀ h₁ h₂
    simp only [h₀, Pi.sub_apply, h₁, h₂, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← he]
  exact (Real.lt_sqrt (norm_nonneg _)).mp hd

end Milton.Bounds
