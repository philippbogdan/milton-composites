import Milton.P9.SweepBounds
import Milton.P9.SweepPlateaus

/-!
# A pressure change across a collar

A single taper family and a single compact domain give the uniform
constant for every piece. For a given tolerance the same positive
direction and amplitude tolerance works at every center.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set
open scoped ContDiff
open PressureSweep

theorem sweep_exists {d : ℕ} (_hd : 2 ≤ d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0)
    {w r B : ℝ} (hw : 0 < w) (hw' : w < 1/32)
    (hr : 0 < r) (hr' : r ≤ w/16) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (o m l : X d) (h₁ : m i = 1) (h₂ : l i = 1) (a b : ℝ),
        ‖m‖ ≤ B → ‖l‖ ≤ B → |a| ≤ B → |b| ≤ B → ‖m-l‖ ≤ δ → |a-b| ≤ δ →
        ∃ σ P Q g, Sweep i p w r hr B C ε o m l h₁ h₂ a b σ P Q g := by
  have h : PressureSweep.Profile p r := ⟨hr,hs,ht,hm,hz⟩
  obtain ⟨D⟩ := PressureSweep.Taper.exists_taper hw hw'
  obtain ⟨C,e⟩ := estimates h D i B
  refine ⟨C,e.pos,fun ε hε => ?_⟩
  obtain ⟨δ,hδ⟩ := close h D i B hε
  refine ⟨δ,hδ.pos,?_⟩
  intro o m l h₁ h₂ a b h₃ h₄ h₅ h₆ h₇ h₈
  have hL := load_moments h D.lo_smooth.continuous D.lo_compact D.lo_mass D.lo_moment o h₁
  have hU := load_moments h D.hi_smooth.continuous D.hi_compact D.φmass D.φmom o h₂
  refine ⟨stress i p r D o m l a b,load i p r D.lo o m,load i p r D.hi o l,
    collar i p r D o m l a b,?_⟩
  exact {
    stress := stress_smooth h D i o m l a b
    lower := load_smooth h i D.lo_smooth o m
    upper := load_smooth h i D.hi_smooth o l
    collar := collar_smooth h D i o m l a b
    stress_support := stress_support h hr' D i o h₃ h₄ a b
    lower_support := load_support h hw hr' le_rfl (by norm_num) D.lo_mem i o h₃
    upper_support := load_support h hw hr' (by norm_num) le_rfl D.hi_mem i o h₄
    collar_support := collar_support h hr' D i o h₃ h₄ a b
    lower_mass := hL.1
    upper_mass := hU.1
    lower_moment := hL.2
    upper_moment := hU.2
    div := stress_div h D o h₁ h₂ a b
    stress_bound := stress_bound h hr' hB e o h₃ h₄ h₅ h₆
    lower_bound := lower_bound h hr' hB e o h₃
    upper_bound := upper_bound h hr' hB e o h₄
    collar_bound := collar_bound h hr' hB hε hδ o h₃ h₄ h₅ h₆ h₇ h₈
    straight := straight D
    lower_axial := lower_axial D hr hr' o h₁ l a b
    upper_axial := upper_axial D hr hr' o m h₂ a b
    lower_strip := lower_strip h hr hr' h₁
    upper_strip := upper_strip h hr hr' h₂ }

end Milton.P9
