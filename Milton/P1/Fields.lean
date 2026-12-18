import Milton.Common.RealModes
import Mathlib.Tactic.FinCases

/-!
Two consequences of the real periodic gradient model. The mean pairing
of two gradient columns vanishes, and the closure of a single component
contains every scalar field missing the perpendicular frequencies.
-/
noncomputable section
namespace Milton.P1

open MeasureTheory Filter Topology Milton.Transport
open scoped InnerProductSpace Milton.Transport

abbrev Col := Fin 2 → H 2

def wave (k : Fin 2 → ℤ) (b : Bool) : Col := fun i => (k i : ℝ) • mode k b

theorem wave_mem (k : Fin 2 → ℤ) (b : Bool) : wave k b ∈ G 2 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k,b,rfl⟩)

theorem closed_span_induction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {P : E → Prop} (hc : IsClosed {e | P e})
    (h : ∀ e ∈ s, P e) (hz : P 0) (ha : ∀ e f, P e → P f → P (e + f))
    (hm : ∀ (c : ℝ) e, P e → P (c • e)) {e : E}
    (he : e ∈ (Submodule.span ℝ s).topologicalClosure) : P e := by
  apply closure_minimal _ hc he
  intro v hv
  exact Submodule.span_induction (p := fun u _ => P u)
    h hz (fun a b _ _ => ha a b) (fun c x _ => hm c x) hv

theorem gradient_induction {P : Col → Prop} (hc : IsClosed {e | P e})
    (h : ∀ k b, P (wave k b)) (hz : P 0)
    (ha : ∀ e f, P e → P f → P (e + f))
    (hm : ∀ (c : ℝ) e, P e → P (c • e)) {e : Col}
    (he : e ∈ G 2) : P e := by
  refine closed_span_induction hc ?_ hz ha hm he
  rintro _ ⟨k,b,rfl⟩
  exact h k b

def unitField : H 2 := Lp.const 2 volume (1 : ℝ)

theorem unitField_eq : unitField = mode (0 : Fin 2 → ℤ) false := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) (1 : ℝ),
    coeFn_mode (0 : Fin 2 → ℤ) false] with x h g
  simp only [unitField, h, Function.const_apply, g]
  simp [UnitAddTorus.mFourier_zero]

theorem constant_eq (a : ℝ) :
    Lp.const 2 (volume : Measure (T 2)) a = a • unitField := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) a,
    Lp.coeFn_smul a unitField, Lp.coeFn_const 2 (volume : Measure (T 2)) (1 : ℝ)] with x h g f
  rw [h,g,Pi.smul_apply,unitField,f]
  simp

theorem gradient_zero {e : Col} (he : e ∈ G 2) (i : Fin 2) : ⟪unitField, e i⟫_ℝ = 0 := by
  refine gradient_induction (P := fun f => ⟪unitField, f i⟫_ℝ = 0) ?_ ?_ ?_ ?_ ?_ he
  · exact isClosed_eq (continuous_const.inner (continuous_apply i)) continuous_const
  · intro k b
    rw [unitField_eq, wave, real_inner_smul_right]
    by_cases hk : k = 0
    · simp [hk]
    · rw [mode_orthogonal _ _ _ _ (Ne.symm hk) (by simpa [eq_comm] using hk), mul_zero]
  · simp
  · intro e f h₁ h₂
    simp only [Pi.add_apply, inner_add_right, h₁, h₂, add_zero]
  · intro c e h
    simp only [Pi.smul_apply, real_inner_smul_right, h, mul_zero]

theorem gradient_integral {e : Col} (he : e ∈ G 2) (i : Fin 2) :
    (∫ x : T 2, e i x) = 0 := by
  rw [← gradient_zero he i, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) (1 : ℝ)] with x hx
  simp only [unitField, Real.inner_apply, hx, Function.const_apply, one_mul]

theorem wave_pairing (k l : Fin 2 → ℤ) (b c : Bool) :
    ⟪wave k b 0, wave l c 1⟫_ℝ = ⟪wave k b 1, wave l c 0⟫_ℝ := by
  simp only [wave, real_inner_smul_left, real_inner_smul_right]
  by_cases h : k = l
  · subst k
    ring
  by_cases h' : k = -l
  · subst k
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  rw [mode_orthogonal k l b c h h']
  simp

theorem wave_gradient_pairing (k : Fin 2 → ℤ) (b : Bool) {f : Col} (hf : f ∈ G 2) :
    ⟪wave k b 0, f 1⟫_ℝ = ⟪wave k b 1, f 0⟫_ℝ := by
  refine gradient_induction (P := fun y =>
    ⟪wave k b 0, y 1⟫_ℝ = ⟪wave k b 1, y 0⟫_ℝ) ?_
    (fun l c => wave_pairing k l b c) ?_ ?_ ?_ hf
  · exact isClosed_eq (continuous_const.inner (continuous_apply _))
      (continuous_const.inner (continuous_apply _))
  · simp
  · intro e f h₁ h₂
    simp only [Pi.add_apply, inner_add_right, h₁, h₂]
  · intro c e h
    simp only [Pi.smul_apply, real_inner_smul_right, h]

theorem gradient_pairing {e f : Col} (he : e ∈ G 2) (hf : f ∈ G 2) :
    ⟪e 0, f 1⟫_ℝ = ⟪e 1, f 0⟫_ℝ := by
  refine gradient_induction (P := fun y => ⟪y 0, f 1⟫_ℝ = ⟪y 1, f 0⟫_ℝ) ?_
    (fun k b => wave_gradient_pairing k b hf) ?_ ?_ ?_ he
  · exact isClosed_eq ((continuous_apply _).inner continuous_const)
      ((continuous_apply _).inner continuous_const)
  · simp
  · intro e f h₁ h₂
    simp only [Pi.add_apply, inner_add_left, h₁, h₂]
  · intro c e h
    simp only [Pi.smul_apply, real_inner_smul_left, h]

theorem approximate_component (i : Fin 2) (f : H 2)
    (h : ∀ k b, k i = 0 → ⟪f, mode k b⟫_ℝ = 0) :
    ∃ g : ℕ → Col, (∀ n, g n ∈ G 2) ∧ Tendsto (fun n => g n i) atTop (𝓝 f) := by
  let p : Col →ₗ[ℝ] H 2 := LinearMap.proj i
  have hle : modes {k | k i ≠ 0} ≤ ((G 2).map p).topologicalClosure := by
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, b, rfl⟩
    have ha : (k i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    refine Submodule.mem_map.mpr ⟨(k i : ℝ)⁻¹ • wave k b, (G 2).smul_mem _ (wave_mem _ _), ?_⟩
    change (k i : ℝ)⁻¹ • ((k i : ℝ) • mode k b) = _
    exact inv_smul_smul₀ ha _
  have hcl : f ∈ closure (↑((G 2).map p) : Set (H 2)) :=
    hle (mem_modes (by intro k b hk; exact h k b (by simpa using hk)))
  obtain ⟨w, hw, hwf⟩ := mem_closure_iff_seq_limit.mp hcl
  choose g hg hg' using fun n => Submodule.mem_map.mp (hw n)
  refine ⟨g, hg, ?_⟩
  have hfun : (fun n => g n i) = w := funext hg'
  rw [hfun]
  exact hwf

theorem axis_gradient (i : Fin 2) (f : H 2)
    (h : ∀ k b, (∃ j, j ≠ i ∧ k j ≠ 0) ∨ k = 0 → ⟪f, mode k b⟫_ℝ = 0) :
    (fun j => if j = i then f else 0) ∈ G 2 := by
  let s : Set (Fin 2 → ℤ) := {k | (∀ j, j ≠ i → k j = 0) ∧ k ≠ 0}
  have hf : f ∈ modes s := by
    refine mem_modes ?_
    intro k b hk
    apply h
    by_cases h0 : k = 0
    · exact Or.inr h0
    left
    by_contra! hn
    exact hk ⟨hn,h0⟩
  refine closed_span_induction (P := fun w => (fun j => if j = i then w else 0) ∈ G 2)
    ?_ ?_ ?_ ?_ ?_ hf
  · have hc : Continuous (fun w : H 2 => fun j => if j = i then w else 0) := by
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · simp only [hj, ite_true]
        exact continuous_id
      · simp [hj, continuous_const]
    exact (Submodule.isClosed_topologicalClosure _).preimage hc
  · rintro _ ⟨k, hk, b, rfl⟩
    have ha : (k i : ℝ) ≠ 0 := by
      apply Int.cast_ne_zero.mpr
      intro hz
      apply hk.2
      funext j
      by_cases hj : j = i
      · rw [hj, hz]; rfl
      · exact hk.1 j hj
    have he : (fun j => if j = i then mode k b else 0) = (k i : ℝ)⁻¹ • wave k b := by
      funext j
      by_cases hj : j = i
      · simp [hj, wave, inv_smul_smul₀ ha]
      · simp [hj, wave, hk.1 j hj]
    rw [he]
    exact (G 2).smul_mem _ (wave_mem _ _)
  · simp only [ite_self]
    exact (G 2).zero_mem
  · intro a b ha hb
    convert (G 2).add_mem ha hb using 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  · intro c a ha
    convert (G 2).smul_mem c ha using 1
    funext j
    by_cases hj : j = i <;> simp [hj]

end Milton.P1
