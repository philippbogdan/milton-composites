import Milton.P3.Indicators
import Milton.Common.Periodic.Uniform
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Approximate an arbitrary measurable phase in L¹ by the real parts of
finite character sums taking values in [0,1]. The last affine change
sets the mean exactly. The construction includes the two pure phases.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

private theorem continuous_approx {A : Set T} (ha : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(T, ℝ), (∀ x, F x ∈ Icc 0 1) ∧ (∫ x : T, |F x - bit A x|) < ε := by
  have hh : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K, hKA, hK, hAK⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top volume _) hh
  obtain ⟨V, hAV, hV, _, hVA⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top volume _) hh
  have hd : Disjoint Vᶜ K := Set.disjoint_left.mpr fun _ hv hk => hv (hAV (hKA hk))
  obtain ⟨F,hF₀,hF₁,hF⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hK hd
  let B := (A \ K) ∪ (V \ A)
  have hm : MeasurableSet B :=
    (ha.diff hK.measurableSet).union (hV.measurableSet.diff ha)
  have hvol : volume.real B < ε := by
    have h₁ : volume.real (A \ K) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal hAK
    have h₂ : volume.real (V \ A) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal hVA
    apply lt_of_le_of_lt (measureReal_union_le _ _)
    linarith
  have hpoint (x : T) : |F x - bit A x| ≤ bit B x := by
    by_cases hx : x ∈ B
    · rw [show bit B x = 1 by simp [bit, hx], abs_le]
      have h := hF x
      have h' := bit_range A x
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
    · have he : F x = bit A x := by
        by_cases h : x ∈ A
        · have hk : x ∈ K := Classical.byContradiction fun hn => hx (Or.inl ⟨h,hn⟩)
          have hf : F x = 1 := hF₁ hk
          simp [hf, bit, h]
        · have hv : x ∈ Vᶜ := fun hv' => hx (Or.inr ⟨hv', h⟩)
          have hf : F x = 0 := hF₀ hv
          simp [hf, bit, h]
      rw [he, sub_self, abs_zero]
      exact (bit_range B x).1
  refine ⟨F, hF, ?_⟩
  apply lt_of_le_of_lt (integral_mono
    ((continuous_int F.continuous).sub (bit_integrable ha)).abs (bit_integrable hm) hpoint)
  rwa [bit_integral hm]

private abbrev polys : Submodule ℂ C(T, ℂ) :=
  Submodule.span ℂ (Set.range UnitAddTorus.mFourier)

private theorem polys_one : (1 : C(T, ℂ)) ∈ polys := by
  rw [← UnitAddTorus.mFourier_zero]
  exact Submodule.subset_span (Set.mem_range_self _)

/-- Affine rescaling preserves finite Fourier support together with the constant term. -/
private theorem affine_real {q : C(T, ℂ)} (hq : q ∈ polys) (a b : ℝ) :
    ∃ p ∈ polys, ∀ x, (p x).re = a * (q x).re + b := by
  refine ⟨(a : ℂ) • q + (b : ℂ) • (1 : C(T, ℂ)), polys.add_mem
    (polys.smul_mem _ hq) (polys.smul_mem _ polys_one), ?_⟩
  intro x
  simp

private theorem bounded_uniform (F : C(T, ℝ)) (hF : ∀ x, F x ∈ Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ polys, (∀ x, (q x).re ∈ Icc 0 1) ∧ ∀ x, |(q x).re - F x| ≤ 2 * δ := by
  obtain ⟨p,hp,hpF⟩ := Periodic.real_uniform F hδ
  let d := 1 + 2 * δ
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨q,hq,hqp⟩ := affine_real hp (1 / d) (δ / d)
  have he (x) : (q x).re = ((p x).re + δ) / d := by rw [hqp]; ring
  refine ⟨q,hq,?_,?_⟩
  · intro x
    obtain ⟨h0,h1⟩ := hF x
    obtain ⟨h₂,h₃⟩ := abs_lt.mp (hpF x)
    rw [he]
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by unfold d; linarith)⟩
  · intro x
    obtain ⟨h0,h1⟩ := hF x
    obtain ⟨h₂,h₃⟩ := abs_lt.mp (hpF x)
    rw [he, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hd, div_le_iff₀ hd]
    unfold d
    constructor <;> nlinarith [mul_nonneg hδ.le h0, mul_le_mul_of_nonneg_left h1 hδ.le]

private theorem bounded_approx {A : Set T} (ha : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ polys, (∀ x, (p x).re ∈ Icc 0 1) ∧
      (∫ x : T, |(p x).re - bit A x|) < ε := by
  obtain ⟨F,hF,hFA⟩ := continuous_approx ha (show 0 < ε / 2 by positivity)
  obtain ⟨q,hq,hbound,hqF⟩ := bounded_uniform F hF (show 0 < ε / 4 by positivity)
  have hpoint (x : T) : |(q x).re - bit A x| ≤ 2 * (ε/4) + |F x - bit A x| :=
    (abs_sub_le _ (F x) _).trans (add_le_add (hqF x) le_rfl)
  have hF' : Integrable (fun x => |F x - bit A x|) := ((continuous_int F.continuous).sub (bit_integrable ha)).abs
  have h : (∫ x : T, |(q x).re - bit A x|) ≤ (∫ x : T, 2 * (ε/4) + |F x - bit A x|) :=
    integral_mono ((real_int q).sub (bit_integrable ha)).abs
      ((integrable_const _).add hF') hpoint
  rw [integral_add (integrable_const _) hF', integral_const, probReal_univ, one_smul] at h
  exact ⟨q,hq,hbound,by linarith only [h,hFA]⟩

private theorem correct_mean {q : C(T, ℂ)} (hq : q ∈ polys)
    (hr : ∀ x, (q x).re ∈ Icc 0 1) {f : ℝ} (hf : f ∈ Icc 0 1) :
    ∃ p : C(T, ℂ), Mask f p ∧
      ((∀ x, (q x).re ≤ (p x).re) ∨ (∀ x, (p x).re ≤ (q x).re)) := by
  let m := ∫ x : T, (q x).re
  have hmi {p : C(T, ℂ)} {a b : ℝ} (he : ∀ x, (p x).re = a * (q x).re + b) :
      (∫ x : T, (p x).re) = a * m + b := by
    simp_rw [he]
    rw [integral_add ((real_int q).const_mul a) (integrable_const b),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rcases lt_trichotomy f m with h|h|h
  · have hm := hf.1.trans_lt h
    let a := f / m
    have ha : 0 ≤ a := div_nonneg hf.1 hm.le
    have ha' : a ≤ 1 := (div_le_one hm).mpr h.le
    obtain ⟨p,hp,he⟩ := affine_real hq a 0
    have hpq (x) : (p x).re ≤ (q x).re := by
      rw [he, add_zero]
      exact mul_le_of_le_one_left (hr x).1 ha'
    refine ⟨p,⟨hp,fun x => ⟨?_, (hpq x).trans (hr x).2⟩, ?_⟩, Or.inr hpq⟩
    · rw [he, add_zero]
      exact mul_nonneg ha (hr x).1
    · rw [hmi he, add_zero]
      exact div_mul_cancel₀ _ hm.ne'
  · exact ⟨q, ⟨hq,hr,h.symm⟩, Or.inl fun _ => le_rfl⟩
  · have hm : 0 < 1 - m := sub_pos.mpr (h.trans_le hf.2)
    let a := (1 - f) / (1 - m)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hf.2) hm.le
    have ha' : a ≤ 1 := (div_le_one hm).mpr (by linarith)
    obtain ⟨p,hp,he⟩ := affine_real hq a (1 - a)
    have hqp (x) : (q x).re ≤ (p x).re := by
      rw [he]
      linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (hr x).2)]
    refine ⟨p,⟨hp,fun x => ⟨(hr x).1.trans (hqp x), ?_⟩, ?_⟩, Or.inl hqp⟩
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_left (hr x).2 ha]
    · rw [hmi he]
      have hmul : a * (1 - m) = 1 - f := div_mul_cancel₀ _ hm.ne'
      linarith only [hmul]

private theorem l1_comparable {p q : C(T, ℂ)}
    (h : ∀ x, (q x).re ≤ (p x).re) :
    (∫ x : T, |(p x).re - (q x).re|) =
      |(∫ x : T, (p x).re) - (∫ x : T, (q x).re)| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono (real_int q) (real_int p) h)),
    ← integral_sub (real_int p) (real_int q)]
  exact integral_congr_ae (Eventually.of_forall (fun x => abs_of_nonneg (sub_nonneg.mpr (h x))))

/-- Exact fraction with no boundary regularity assumptions on the phase. -/
theorem mask_approx {A : Set T} (ha : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(T, ℂ), Mask (volume.real A) p ∧
      (∫ x : T, |(p x).re - bit A x|) < ε := by
  obtain ⟨q,hq,hbound,hqA⟩ := bounded_approx ha (show 0 < ε / 2 by positivity)
  have hf : volume.real A ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨p,hp,hpq⟩ := correct_mean hq hbound hf
  have he : (∫ x : T, |(p x).re - (q x).re|) =
      |(∫ x : T, (p x).re) - (∫ x : T, (q x).re)| := by
    rcases hpq with h|h
    · exact l1_comparable h
    · simp_rw [abs_sub_comm (p _).re (q _).re]
      rw [abs_sub_comm (∫ x : T, (p x).re)]
      exact l1_comparable h
  have hclose : (∫ x : T, |(p x).re - (q x).re|) < ε / 2 := by
    rw [he, hp.2.2, ← bit_integral ha, abs_sub_comm, ← integral_sub (real_int q) (bit_integrable ha)]
    exact abs_integral_le_integral_abs.trans_lt hqA
  have h₁ : Integrable (fun x => |(p x).re - (q x).re|) := ((real_int p).sub (real_int q)).abs
  have h₂ : Integrable (fun x => |(q x).re - bit A x|) := ((real_int q).sub (bit_integrable ha)).abs
  have h₃ := ((real_int p).sub (bit_integrable ha)).abs
  have h : (∫ x : T, |(p x).re - bit A x|) ≤
      ∫ x : T, |(p x).re - (q x).re| + |(q x).re - bit A x| :=
    integral_mono h₃ (h₁.add h₂) (fun x => abs_sub_le (p x).re (q x).re (bit A x))
  rw [integral_add h₁ h₂] at h
  exact ⟨p,hp,by linarith only [h, hclose, hqA]⟩

end Milton.P3
