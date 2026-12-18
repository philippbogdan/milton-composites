import Milton.P8.RimOpening
import Milton.Common.SmoothApprox

/-!
# A common periodic opening for the dual tests

Choose cubes compactly inside the open extreme phase in one period.
Periodize their open union. Every fixed dual trial, when mollified at
sufficiently small scale, vanishes exactly on this entire opening.
-/

noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {O : Set (X d)} {c : Cell d} {δ : ℝ}

theorem open_wrap (ho : IsOpen O) (hu : O ⊆ openPeriod L) :
    IsOpen (wrap L ⁻¹' O) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n,hn⟩ := wrap_translate L x
  let a := L (fun i => (n i : ℝ))
  have hf : Continuous (fun y : X d => y + a) := continuous_id.add continuous_const
  have hxa : x + a ∈ O := hn.symm ▸ (show wrap L x ∈ O from hx)
  filter_upwards [(hf.tendsto x).eventually (ho.mem_nhds hxa)] with y hy
  have he : wrap L y = y + a := (wrap_add L n y).symm.trans (wrap_eq_self (hu hy))
  rw [mem_preimage,he]
  exact hy

theorem hole_per (c : Cell d) :
    periodic c.lattice (fun x => x ∈ interior c.solidᶜ) := by
  intro n x
  let e := Homeomorph.addRight (c.lattice (fun i => ↑(n i)))
  have he : e ⁻¹' c.solid = c.solid := Set.ext fun y => iff_of_eq (c.repeats n y)
  change (x ∈ e ⁻¹' interior c.solidᶜ) = (x ∈ interior c.solidᶜ)
  rw [e.preimage_interior,preimage_compl,he]

theorem hole_mass (hr : c.avg (frontier c.solid) = 0) :
    c.avg.real (interior c.solidᶜ ∩ openPeriod c.lattice) = 1 - c.frac := by
  have hf : ∀ᵐ x ∂c.avg, x ∉ frontier c.solidᶜ := ae_iff.mpr (by simpa using hr)
  have he : interior c.solidᶜ ∩ openPeriod c.lattice =ᵐ[c.avg] c.solidᶜ := by
    filter_upwards [hf, ae_mem_openPeriod c.lattice] with x hx hp
    exact ⟨fun h => interior_subset h.1,
      fun h => ⟨by_contra fun hn => hx ⟨subset_closure h,hn⟩,hp⟩⟩
  rw [measureReal_congr he, measureReal_compl₀ (μ := c.avg) c.measurable]
  simp [Cell.frac]

structure Mask (c : Cell d) (δ : ℝ) (O : Set (X d)) : Prop where
  isOpen : IsOpen O
  per : periodic c.lattice (fun x => x ∈ O)
  solid : c.solid ⊆ Oᶜ
  small : c.avg.real Oᶜ - c.frac ≤ δ
  inner : ∃ K, IsCompact K ∧ K ⊆ interior c.solidᶜ ∧ ∀ x ∈ O, wrap c.lattice x ∈ K

theorem mask_exists (hr : c.avg (frontier c.solid) = 0) (hd : 0 < δ) :
    ∃ O, Mask c δ O := by
  obtain ⟨U,K,hu,hk,huk,hki,_,he⟩ := periodApprox
    (isOpen_interior.inter (isOpen_openPeriod c.lattice) :
      IsOpen (interior c.solidᶜ ∩ openPeriod c.lattice)) inter_subset_right hd
  have hu' : U ⊆ openPeriod c.lattice := huk.trans (hki.trans inter_subset_right)
  let O := wrap c.lattice ⁻¹' U
  have ho : IsOpen O := open_wrap hu hu'
  refine ⟨O,ho,?_,?_,?_,K,hk,hki.trans inter_subset_left,fun _ hx => huk hx⟩
  · intro n x
    simp only [O,mem_preimage,wrap_add]
  · intro x hx hxo
    have hm : wrap c.lattice x ∈ interior c.solidᶜ := (hki (huk hxo)).1
    obtain ⟨n,hn⟩ := wrap_translate c.lattice x
    rw [← hn] at hm
    replace hm : x ∈ interior c.solidᶜ := Eq.mp (hole_per c n x) hm
    exact (interior_subset hm) hx
  · have hsub : U ⊆ O := by
      intro x hx
      rw [show O = wrap c.lattice ⁻¹' U from rfl, mem_preimage, wrap_eq_self (hu' hx)]
      exact hx
    have hm : c.avg.real U ≤ c.avg.real O := measureReal_mono hsub
    rw [measureReal_compl₀ (μ := c.avg) ho.measurableSet.nullMeasurableSet,probReal_univ]
    change c.avg.real (interior c.solidᶜ ∩ openPeriod c.lattice) - c.avg.real U ≤ δ at he
    rw [hole_mass hr] at he
    linarith

theorem Mask.frac (hm : Mask c δ O) : |c.avg.real Oᶜ - c.frac| ≤ δ := by
  rw [abs_of_nonneg (show 0 ≤ c.avg.real Oᶜ - c.frac from
    sub_nonneg.mpr (measureReal_mono (μ := c.avg) hm.solid))]
  exact hm.small

theorem Mask.zero {k : ℕ → X d → ℝ} {p : Phase} {H : V d} {y : Field d}
    (hm : Mask c δ O) (hs : Smoothing c.lattice k) (hy : dual c p H y) :
    ∀ᶠ n in atTop, ∀ x ∈ O, convField c.lattice (k n) y x = 0 := by
  obtain ⟨K,hk,hki,hcover⟩ := hm.inner
  have hz : ∀ᵐ x ∂c.avg, x ∈ interior c.solidᶜ → y x = 0 :=
    hy.2.mono fun _ hx h => hx (interior_subset h)
  have h := hs.field_zero (primal_atMean hy.1) hk isOpen_interior hki (hole_per c) hz
  filter_upwards [h] with n hn x hx
  obtain ⟨m,he⟩ := wrap_translate c.lattice x
  rw [← hs.field_per y n m x,he]
  exact hn _ (hcover x hx)

end Milton.P8.Rim
