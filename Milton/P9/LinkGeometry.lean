import Milton.P9.Link
import Milton.P9.BlockGeometry
import Milton.P8.PatchFacts

/-!
The end loads are compact in the central period. The loads near the
high faces also lie in the shifted period. Those near a low face enter
the shifted period after translating by their own period vector.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic Milton.P8 Set

variable {d M : ℕ} {w : ℝ} {L : Lattice d} {x : X d}
  {i : Fin d} {k : FaceTile M i}

theorem cubic_inside (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hx : ∀ j, 0 < x j ∧ x j < M) : x ∈ openPeriod L := by
  have hm : 0 < (M:ℝ) := by linarith [h.large]
  refine ⟨fun j => x j / (M:ℝ),mem_openCube.mpr (fun j => ?_),?_⟩
  · exact ⟨div_pos (hx j).1 hm,(div_lt_one hm).mpr (hx j).2⟩
  · rw [hL]
    funext j
    exact mul_div_cancel₀ _ hm.ne'

theorem crossing (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hx : ∀ j, 8*w < x j ∧ x j < M+8*w) : x ∈ shifted L (baseShift d w) := by
  apply cubic_inside h hL (x := x - baseShift d w)
  intro j
  simp only [Pi.sub_apply,baseShift]
  constructor <;> linarith [(hx j).1,(hx j).2]

theorem transverse {u v : ℝ} (hx : x ∈ tileSlot i k u v) {j : Fin d} (hj : j ≠ i) :
    1/4 ≤ x j ∧ x j ≤ M - (1/4:ℝ) := by
  have ht := abs_le.mp (hx.2 j hj)
  simp only [tileCenter,dite_eq_right hj] at ht
  constructor <;> linarith [ht.1,ht.2,index_le (k ⟨j,hj⟩),index_nonneg (k ⟨j,hj⟩)]

theorem slot_high (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hx : x ∈ tileSlot i k ((M:ℝ)-6*w) ((M:ℝ)-3*w)) :
    x ∈ openPeriod L ∩ shifted L (baseShift d w) := by
  have ht (j : Fin d) : 8*w < x j ∧ x j < M := by
    by_cases hj : j = i
    · subst j
      constructor <;> linarith [hx.1.1,hx.1.2,h.large,h.pos,h.small]
    · constructor <;> linarith [(transverse hx hj).1,(transverse hx hj).2,h.small]
  constructor
  · exact cubic_inside h hL fun j => ⟨by linarith [(ht j).1,h.pos],(ht j).2⟩
  · exact crossing h hL fun j => ⟨(ht j).1,by linarith [(ht j).2,h.pos]⟩

theorem period_step (hL : ∀ x, L x = (M:ℝ) • x) (i : Fin d) :
    periodStep L i = step M i := hL _

theorem slot_low (h : Size M w) (hL : ∀ x, L x = (M:ℝ) • x)
    (hx : x ∈ tileSlot i k (3*w) (6*w)) :
    x ∈ openPeriod L ∧ x + periodStep L i ∈ shifted L (baseShift d w) := by
  constructor
  · apply cubic_inside h hL
    intro j
    by_cases hj : j = i
    · subst j
      constructor <;> linarith [hx.1.1,hx.1.2,h.large,h.pos,h.small]
    · constructor <;> linarith [(transverse hx hj).1,(transverse hx hj).2]
  · apply crossing h hL
    intro j
    rw [period_step hL]
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply,step,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      constructor <;> linarith [hx.1.1,hx.1.2,h.large,h.pos,h.small]
    · simp only [Pi.add_apply,step,Pi.smul_apply,Pi.single_eq_of_ne hj,smul_zero,add_zero]
      constructor <;> linarith [(transverse hx hj).1,(transverse hx hj).2,h.small,h.pos]

end Milton.P9.Central
