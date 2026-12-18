import Milton.P9.PlanarLayout
import Milton.P9.PlanarBound
import Milton.P9.Core

/-! A periodic Airy response can be checked locally. The only support
conditions beyond the large block are on the two strips. Increasing the
period also leaves any prescribed inner cube in lattice coordinates. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P8 Milton.P11 MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Size
variable {g : Size} {G : Chart} {Z : Pt → ℝ} {H : V 2} {i : I} {x : Pt}
variable {A J : Type} {q : A → Bar 2} {K : J → Set Pt}

theorem Corners.local_field (hc : g.Corners G Z) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    (H : V 2) (hx : |x i| < 12*g.a) (ht : x (perp i) ∈ Icc 0 g.M) :
    g.field H G x = airy (fun y => quad H y + G i y) x := by
  apply airy_recover H (hc.sm hs)
  filter_upwards [hc.face i hx ht] with y hy
  rw [hy]

theorem Corners.germ_field (hc : g.Corners G Z) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    (hx : |x i| < 12*g.a) (ht : x (perp i) ∈ Icc 0 g.M)
    {f : Pt → ℝ} (hf : (fun y => quad H y + G i y) =ᶠ[𝓝 x] f) :
    g.field H G x = airy f x := by
  rw [hc.local_field hs H hx ht,airy_local hf]

theorem field_add_period {y : Field 2} (h : periodic g.L y) (i : I) (x : Pt) :
    y (x+g.period i) = y x := by
  rw [period_eq]
  exact h _ _

theorem site_of_strip {y : Field 2} (hp : periodic g.L y)
    (hb : ∀ x ∈ g.block, Site g K q x)
    (hs : ∀ (i : I) (x : Pt), |x i| < g.b → x (perp i) ∈ Icc 0 g.M →
      y x ≠ 0 → Site g K q x) (x : Pt) (hx : y x ≠ 0) : Site g K q x := by
  obtain ⟨n,hn⟩ := wrap_translate g.L x
  rw [← hp n x,hn] at hx
  rw [← Site.periodic g K q n x,hn]
  let z := wrap g.L x
  change Site g K q z
  have hz : z ∈ g.box := g.wrap_mem x
  by_cases h : z ∈ g.block
  · exact hb _ h
  rw [mem_block] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  rcases lt_or_ge (z i) g.b with hl|hl
  · exact hs i z (by rw [abs_of_nonneg (hz i).1]; exact hl) (hz _) hx
  have ht : z - g.period i + g.period i = z := sub_add_cancel _ _
  rw [← ht]
  apply Site.add_period
  apply hs i
  · simp only [Pi.sub_apply,period,xy_ax]
    rw [abs_of_nonpos (sub_nonpos.mpr (hz i).2)]
    linarith [hi hl]
  · simpa [period] using hz (perp i)
  · rw [← field_add_period hp i,ht]
    exact hx

theorem Corners.response (hc : g.Corners G Z) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    {B : ℝ} (he : ∀ x, ‖g.field H G x‖ ≤ B)
    (hb : ∀ x ∈ g.block, Site g K q x)
    (hf : ∀ (i : I) (x : Pt), |x i| < g.b → x (perp i) ∈ Icc 0 g.M →
      g.field H G x ≠ 0 → Site g K q x)
    (ha : ∀ a, Axial (q a) (g.field H G)) : Response g K q H B (g.field H G) := by
  have hd := hc.sm hs
  have hp := hc.per hs H
  refine ⟨contDiff_const.add (airy_smooth hd),hp,?_,?_,?_,he,site_of_strip hp hb hf,ha⟩
  · let c : Cell 2 := ⟨g.L,∅,MeasurableSet.empty.nullMeasurableSet,fun _ _ => rfl⟩
    exact (airy_stress c hd (g.extend_periodic _) H).1.2.2
  · intro x i
    change ∑ j, partialX j (fun t => H.val (i,j) +
        (airy (g.extend (g.paste G)) t).val (i,j)) x = 0
    simp only [partialX_add contDiff_const (contDiff_coeff (airy_smooth hd) _ _),
      partialX_const,zero_add]
    exact airy_div hd x i
  · intro x hx
    rw [field,airy_local (hc.core_zero hx),airy_const,add_zero]

theorem inner_core {η : ℝ} (h : 100 ≤ η*g.M) : Core g.L η ⊆ g.core := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_square.mpr
  intro i
  rw [L_apply]
  have hw : g.w ≤ 1 := by unfold w; linarith [g.tiny]
  constructor
  · linarith [mul_lt_mul_of_pos_left (hx i).1 g.mpos]
  · linarith [mul_lt_mul_of_pos_left (hx i).2 g.mpos]

end Size

theorem Available.core {R : Submodule ℝ (V 2)} (h : Available R)
    (η : ℝ) (hη : 0 < η) :
    BarsOn R (fun L K => cubic L K ∧ Core L η ⊆ K) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hc⟩ := coefficient_bound
  refine ⟨density,density_smooth,density_support,density_mass,density_first,
    C*B,mul_nonneg (by linarith) hB,fun δ hδ => ?_⟩
  obtain ⟨g,J,A,iJ,iA,K,q,hs,hn⟩ := h (min δ η) (lt_min hδ hη)
  have hd := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) g.mpos.le)
  have he := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) g.mpos.le)
  obtain ⟨c,hl,hf⟩ := hn.frame hB hC hc hd
  refine ⟨A,iA,c,_,_,q,hf,?_⟩
  rw [hl]
  exact ⟨⟨g.M,g.mpos,fun _ => rfl⟩,Size.inner_core he⟩

end Milton.P9.Planar
