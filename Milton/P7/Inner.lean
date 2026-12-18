import Milton.P7.Geometry

/-! Transfer the second obstacle to the torus and integrate its trace.
This gives the exact shell area and both contact fields for one geometry. -/

noncomputable section
namespace Milton.P7.Packing

open Set Filter MeasureTheory
open scoped Topology

variable {O : Set Plane} (P : Packing O) (u : P.Solution) {U : Fin 2 → W}

def innerTrace (F s : Set T) (z : T) : ℝ :=
  s.indicator (fun _ => (1 : ℝ)) z - F.indicator (fun _ => (17/32 : ℝ)) z

def innerValue (F : Set T) (z : T) : ℝ :=
  F.indicator (fun _ => (-(17/64) : ℝ)) z

lemma trace_identity (h : Filled O U) :
    ∀ᵐ x : Plane, x ∈ tile → ∀ᶠ n in atTop,
      (17/64) * lap (u.h n) (u.f n) x =
      innerTrace (projected '' O) (projected '' P.shell u) (projected x) * (u.h n)^2 := by
  filter_upwards [P.exterior_iso u h, P.cavity_iso u h.op h.subset_square] with x he hc
  intro hxt
  have ho := projected_mem_iff h.subset_tile hxt
  have hs := projected_mem_iff ((P.shell_subset u).trans h.subset_tile) hxt
  by_cases hxs : x ∈ P.shell u
  · filter_upwards [P.shell_free u h.op h.subset_square hxs] with n hn
    rw [hn, innerTrace, indicator_of_mem (hs.mpr hxs), indicator_of_mem (ho.mpr hxs.1)]
    ring
  by_cases hxo : x ∈ O
  · filter_upwards [hc hxo hxs] with n hn
    rw [hn.lap_eq, innerTrace, indicator_of_notMem (mt hs.mp hxs), indicator_of_mem (ho.mpr hxo)]
    ring
  · filter_upwards [he hxt hxo] with n hn
    rw [hn.lap_eq, innerTrace, indicator_of_notMem (mt hs.mp hxs), indicator_of_notMem (mt ho.mp hxo)]
    ring

lemma iso_identity (h : Filled O U) :
    ∀ᵐ x : Plane, x ∈ tile → projected x ∈ (projected '' P.shell u)ᶜ →
      ∃ r : ℝ, (17/64) * r = innerValue (projected '' O) (projected x) ∧
        ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x r := by
  filter_upwards [P.exterior_iso u h, P.cavity_iso u h.op h.subset_square] with x he hc
  intro hxt hxs
  have ho := projected_mem_iff h.subset_tile hxt
  have hn : x ∉ P.shell u := fun hx => hxs (mem_image_of_mem _ hx)
  by_cases hxo : x ∈ O
  · refine ⟨-1, ?_, hc hxo hn⟩
    rw [innerValue, indicator_of_mem (ho.mpr hxo)]
    ring
  · refine ⟨0, ?_, he hxt hxo⟩
    rw [innerValue, indicator_of_notMem (mt ho.mp hxo), mul_zero]

theorem contact_fields (h : Filled O U) :
    ∃ V : Fin 2 → W, volume.real (projected '' P.shell u) = 1/4 ∧
      Contacts (projected '' P.shell u) (projected '' O) U V := by
  let F := projected '' O
  let s := projected '' P.shell u
  have hs : MeasurableSet s := (projected_open _ (P.shell_open u h.op h.subset_square)).measurableSet
  have hF : MeasurableSet F := (projected_open _ h.op).measurableSet
  have hsub : s ⊆ F := image_mono (P.shell_subset u)
  have htr : Measurable (innerTrace F s) :=
    (measurable_const.indicator hs).sub (measurable_const.indicator hF)
  have hiso : Measurable (innerValue F) := measurable_const.indicator hF
  obtain ⟨hz, V, hv, ht, hi⟩ := u.transfer (by norm_num) (17/64)
    htr hiso hs.compl (P.trace_identity u h) (P.iso_identity u h)
  refine ⟨V, ?_, ⟨hsub, h.hess, hv, h.localIso, ?_, ?_, ?_⟩⟩
  · unfold innerTrace at hz
    rw [integral_sub ((integrable_const _).indicator hs) ((integrable_const _).indicator hF),
      integral_indicator_const _ hs, integral_indicator_const _ hF, smul_eq_mul, smul_eq_mul,
      mul_one, show volume.real F = 8/17 from h.projected_area] at hz
    change volume.real s = _
    linarith
  · filter_upwards [hi, h.extTrace] with z hi' he
    intro hz
    refine ⟨he hz, ?_⟩
    have hn : z ∈ sᶜ := fun hzs => hz (hsub hzs)
    specialize hi' hn
    rw [innerValue, indicator_of_notMem hz, Complex.ofReal_zero] at hi'
    exact hi'
  · filter_upwards [ht] with z ht'
    intro hz
    rw [innerTrace, indicator_of_mem hz, indicator_of_mem (hsub hz)] at ht'
    rw [ht']
    norm_num
  · filter_upwards [hi] with z hi'
    intro hz hn
    specialize hi' hn
    rw [innerValue, indicator_of_mem hz] at hi'
    simpa using hi'

end Milton.P7.Packing
