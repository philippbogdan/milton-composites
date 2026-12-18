import Milton.P4.CoreBound
import Milton.P4.Reversal

/-!
One band of reversed fields. The first result accepts any estimate
of the core variance at a crossing. This gives the moderate-scale
bound without a weak-contrast hypothesis.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β δ R r : ℝ} {s : Sample (Label b)}

def yLabel (t δ R : ℝ) (i : Label b) : Prop :=
  i.χ = 1 ∧ R ≤ ‖Y t i‖ ∧ ‖Y t i‖ ≤ 2*R ∧ area (Y t i) ≤ -δ*R^2

def yBand (t δ R : ℝ) (i : Label b) : ℝ := mark (yLabel t δ R i) (‖Y t i‖^2)

def yAtom (t δ R : ℝ) (j : Fin 4) (i : Label b) : ℝ :=
  mark (yLabel t δ R i ∧ avoids δ R j (Y t i)) (‖Y t i‖^2)

theorem y_entry (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R)
    {i : Label b} (h : yLabel t δ R i) (j : Fin 4) :
    ¬Outside coreDet (center δ R) (yRadius δ R j) (coreData t i) := by
  obtain ⟨z,hz,hs⟩ := shift_reverse hδ hδ' hR h.2.2.1 h.2.2.2
  intro ho
  apply ho z (y_inside hδ hδ' hR hs ((shift_norm hz).trans h.2.2.1) j)
  simpa only [coreDet, coreData, coreA, h.1, one_smul, Complex.ofReal_one,
    shiftDet] using hz

theorem y_point (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (j : Fin 4)
    {z : ℂ} (hz : ‖z-center δ R‖ = yRadius δ R j) {w : CMat} (hw : ‖w‖ = 1)
    (t : ℝ) (i : Label b) :
    yAtom t δ R j i ≤ 10^37/δ^10 * residual t w ((-z) • w) i := by
  apply mark_le (mul_nonneg (by positivity) (residual_nonneg _ _ _ _))
  rintro ⟨h,ha⟩
  rw [residual, h.1, one_mul]
  exact avoids_area hδ hδ' hR hz ha h.2.2.1 w hw

theorem Balanced.y_band (h : Balanced t s)
    (hb : 0 < b) (hb' : b ≤ 1/2) (ht : 1/3 < t) (herr : s.E (errorWeight t) ≤ 8)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hs : 1000*Real.sqrt b < margin δ R)
    {P : Label b → ℝ} (hp : ∀ i, 0 ≤ P i)
    (hcost : ∀ u : Sample (Label b), Layer t u → ∀ z : ℂ,
      margin δ R ≤ z.re → ‖z‖ ≤ 2*reach δ R →
      ∀ w : CMat, ‖w‖ = 1 → CoreMean u t w ((-z) • w) →
      u.E (residual t w ((-z) • w)) ≤ u.E P) :
    s.E (yBand t δ R) ≤ 4 * (10^37/δ^10 * s.E P) := by
  apply h.valid.cover_four (G := yAtom t δ R) (fun _ _ => mark_nonneg _ (sq_nonneg _))
  · intro i
    obtain ⟨j,hj⟩ := avoids_some hδ hR (Y t i)
    refine ⟨j, ?_⟩
    apply mark_le (mark_nonneg _ (sq_nonneg _))
    intro hi
    exact (mark_eq (And.intro hi hj) _).ge
  intro j
  rw [← E_mul]
  apply Sample.cut_le (data := coreData t) (Layer.hereditary t)
    (core_family.passage (center δ R) (yRadius_pos hδ hδ' hR j).le) _ _ h.layer
  · intro z hz
    exact h.core_clear hb hb' ht herr (hs.trans_le (y_disk hδ hR hz).1)
  · intro i _ ho
    apply mark_le (mul_nonneg (by positivity) (hp i))
    exact fun hi => (y_entry hδ hδ' hR hi.1 j ho).elim
  · intro u hu hh
    obtain ⟨z,hz,he⟩ := hh
    obtain ⟨w,hw,hm⟩ := core_probe he
    have hx := hu.laws.valid.mono (y_point hδ hδ' hR j hz hw t)
    rw [E_mul] at hx ⊢
    obtain ⟨h₁,h₂⟩ := y_disk hδ hR hz.le
    exact hx.trans (mul_le_mul_of_nonneg_left (hcost u hu z h₁ h₂ w hw hm) (by positivity))

theorem eig_price (hb : 0 < b) (hδ : 0 < δ) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ ≤ 2*reach δ R) :
    3*b*‖-z‖^2 / margin δ R ≤ 10^10 * (b*R/δ^3) := by
  rw [norm_neg]
  have hp := margin_pos hδ hR
  calc
    _ ≤ 3*b*(2*reach δ R)^2 / margin δ R := by gcongr
    _ ≤ _ := by unfold reach margin; field_simp; norm_num

theorem Balanced.moderate_band (h : Balanced t s)
    (hb : 0 < b) (hb' : b ≤ 1/2) (ht : 1/3 < t) (herr : s.E (errorWeight t) ≤ 8)
    (hd : dCost s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hR : 0 < R) (hs : 1000*Real.sqrt b < margin δ R) :
    s.E (yBand t δ R) ≤ 10^50 * (b*R/δ^13 + Real.sqrt b/δ^10) := by
  let P (i : Label b) := (10^10 * (b*R/δ^3))*‖i.D‖^2 + 12*Real.sqrt b * errorWeight t i
  have hp (i : Label b) : 0 ≤ P i := by
    unfold P
    have := errorWeight_nonneg hb t i
    positivity
  apply le_trans (h.y_band hb hb' ht herr hδ hδ' hR hs hp ?_)
  · unfold P
    rw [E_add, E_mul, E_mul]
    change 4 * (10^37/δ^10 * (10^10 * (b*R/δ^3) * dCost s + _)) ≤ _
    calc
      _ ≤ 4 * (10^37/δ^10 * (10^10 * (b*R/δ^3)*1 + 12*Real.sqrt b * 8)) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith only [mul_pos hb hR, mul_nonneg (Real.sqrt_nonneg b) (pow_pos hδ 3).le]
  · intro u hu z hz hz' w hw he
    unfold P
    rw [E_add, E_mul, E_mul]
    have hm := hu.moderate hb (margin_pos hδ hR) (by rw [Complex.neg_re]; linarith :
      (-z).re ≤ -margin δ R) hw he
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_right (eig_price hb hδ hR hz')
      (dCost_nonneg hu.laws.valid)) le_rfl)

theorem Control.large_band (h : Control t β s)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hs : 1000*Real.sqrt b < margin δ R)
    (hr : 0 < r) (hr' : r ≤ 1) (hg : 2*r/b ≤ margin δ R) :
    s.E (yBand t δ R) ≤ 10^65 * (Real.sqrt b / (δ^10 * r^10)) := by
  let P (i : Label b) := largeCost r i + 12*Real.sqrt b * errorWeight t i
  have hp (i : Label b) : 0 ≤ P i :=
    add_nonneg (largeCost_nonneg _ i) (mul_nonneg (by positivity) (errorWeight_nonneg h.hb t i))
  apply le_trans (h.y_band h.hb h.hb' h.ht h.errorWeight_le hδ hδ' hR hs hp ?_)
  · unfold P
    rw [E_add, E_mul]
    have hx := h.largeCost_le hr hr'
    have hy := h.errorWeight_le
    have hz : Real.sqrt b ≤ Real.sqrt b/r^10 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right (Real.sqrt_nonneg b) (pow_le_one₀ hr.le hr'))
    calc
      _ ≤ 4 * (10^37/δ^10 * (10^25 * (Real.sqrt b/r^10) + 12*(Real.sqrt b/r^10)*8)) := by
        have := h.valid.nonneg (errorWeight_nonneg h.hb t)
        gcongr
      _ ≤ _ := by
        have hb := h.hb
        field_simp
        norm_num
  · intro u hu z hz _ w hw he
    unfold P
    rw [E_add, E_mul]
    exact hu.large h.hb hr h.htpos.le (hg.trans hz) hw he

end Milton.P4
