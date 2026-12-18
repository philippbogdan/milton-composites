import Milton.P8.RimPhase
import Milton.P8.RimEnergy
import Milton.P8.RimStress
import Milton.P8.RimStrain
import Milton.P8.SmoothTests

/-!
# Simultaneous smooth trials for cube insertion

Smooth the primal tests first, so that deleting a small part of the
original extreme phase has controlled cost. Fix the resulting opening.
The dual tests can then be smoothed so that they vanish on it exactly,
because their full original energy already equals their solid energy.
All tests admit localized copies with bounds independent of the core.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace Rim

variable {d : ℕ} {D : Tensor d} {c : Cell d} {p : Phase} {F : V d} {z : Field d}
  {k : ℕ → X d → ℝ} {ε δ : ℝ} {O : Set (X d)}

theorem conv_copies (hs : Smoothing c.lattice k) (hz : primal c p F z) (n : ℕ) :
    Copies p F (convField c.lattice (k n) z) := by
  cases p with
  | void =>
    obtain ⟨w,hw,hp,he⟩ := hs.field_strain hz n
    exact strain_copies hw hp he
  | rigid =>
    have h := primal_atMean hz
    exact smooth_stress_copies (hs.field_smooth h n) (hs.field_per z n)
      (hs.field_mean h n) (hs.field_div hz n)

theorem prepare (hs : Smoothing c.lattice k) (hz : primal c p F z) (n : ℕ)
    (hc : (∫ x in Oᶜ, quad D (convField c.lattice (k n) z x) ∂c.avg)
      ≤ energy c D z + ε) :
    Prepared c p D F z O ε (convField c.lattice (k n) z) := by
  have hu := (hs.field_smooth (primal_atMean hz) n).continuous
  have hp := hs.field_per z n
  obtain ⟨C,hC,hc'⟩ := periodic_bound hu hp
  obtain ⟨B,hB,h⟩ := conv_copies hs hz n
  refine ⟨hu,hp,hc,max B C,hB.trans (le_max_left _ _),
    fun x => (hc' x).trans (le_max_right _ _),fun K hk hku => ?_⟩
  filter_upwards [h K hk hku] with r hr
  obtain ⟨u,hl,hu',he,hb⟩ := hr
  exact ⟨u,hl,hu',he,fun x hx => (hb x hx).trans (le_max_left _ _)⟩

theorem primal_ready (hs : Smoothing c.lattice k) (hD : psd D) (hz : primal c p F z)
    (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ O, Mask c δ O → ∃ u, Prepared c p D F z O ε u := by
  have ha := primal_atMean hz
  obtain ⟨n,hn⟩ := (smoothed_cost hs hD ha c.solid (half_pos hε)).exists
  let u := convField c.lattice (k n) z
  have hu : Continuous u := (hs.field_smooth ha n).continuous
  obtain ⟨B,hB,hb⟩ := periodic_bound hu (hs.field_per z n)
  let C := ‖D‖ * B^2
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_scale.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with δ hd O ho
  refine ⟨u,prepare hs hz n ?_⟩
  have hi := integrable_quad D (memLp_continuous c hu)
  refine (enlarge_cost ho.solid ho.isOpen.measurableSet.compl (measure_ne_top _ _)
    hi.integrableOn (fun x _ => qBound_of_norm D (hb x))).trans ?_
  have hle : C*(c.avg.real Oᶜ-c.frac) ≤ C*δ := mul_le_mul_of_nonneg_left ho.small hC
  change (∫ x in c.solid, quad D (u x) ∂c.avg) ≤ energy c D z + ε/2 at hn
  change (∫ x in c.solid, quad D (u x) ∂c.avg) + C*(c.avg.real Oᶜ-c.frac) ≤ _
  linarith

theorem dual_ready (hs : Smoothing c.lattice k) (hD : psd D) (hz : dual c p F z)
    (hε : 0 < ε) (hm : Mask c δ O) :
    ∃ u, Prepared c p.other D F z O ε u ∧ ∀ x ∈ O, u x = 0 := by
  have ha := primal_atMean hz.1
  have he := smoothed_cost hs hD ha Set.univ hε
  obtain ⟨n,hn,hz'⟩ := (he.and (hm.zero hs hz)).exists
  have hu := (hs.field_smooth ha n).continuous
  have hi := integrable_quad D (memLp_continuous c hu)
  refine ⟨_,prepare hs hz.1 n ?_,hz'⟩
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => hD.2 _)).trans ?_
  have hfull : energy c D z = ∫ x, quad D (z x) ∂c.avg := by
    unfold energy
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz.2] with x hx hx'
    rw [hx hx',quad_at_zero]
  rw [hfull]
  simpa only [Measure.restrict_univ] using hn

end Rim

open Rim in
theorem smoothTests : SmoothTests := by
  intro d _ p D hD c hr n m F z H y hz hy ε hε
  obtain ⟨k,hs⟩ := smoothing_exists c.lattice
  have h := eventually_all.mpr (fun i => primal_ready hs (pd_psd hD) (hz i) hε)
  obtain ⟨δ,⟨hδ,ha⟩,hδ'⟩ := ((h.and (tendsto_scale.eventually (gt_mem_nhds hε))).and
    self_mem_nhdsWithin).exists
  obtain ⟨O,hm⟩ := mask_exists hr (show 0 < δ from hδ')
  refine ⟨O,hm.isOpen,hm.per,hm.frac.trans (show δ < ε from ha).le,
    fun i => hδ i O hm,fun j => ?_⟩
  exact dual_ready hs (pd_psd (inverse_pd hD)) (hy j) hε hm

end Milton.P8
