import Milton.P11.Fraction

/-! A single periodic geometry with the prescribed solid fraction,
exact zero bulk and shear nine tenths of the solid shear. -/

noncomputable section
namespace Milton.P11
open Milton.Porous Milton.Elastic Milton.P8

theorem concrete_sheet :
    ∃ c : Cell 2, c.frac = 19/20 ∧ finiteInterface c ∧
      ∀ μ : ℝ, 0 < μ → incompressible c μ 0 (9*μ/10) := by
  obtain ⟨c,hc,hi,h⟩ := Transfer.prescribe (f := 19/20) (s := 9/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨c,hc,hi,fun μ hμ => by rw [show 9*μ/10=μ*(9/10) by ring]; exact h μ hμ⟩

theorem concrete : Concrete := by
  intro μ hμ
  obtain ⟨c,hc,_,h⟩ := concrete_sheet
  exact ⟨by linarith,c,hc,h μ hμ⟩

end Milton.P11
