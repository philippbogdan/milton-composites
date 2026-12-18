import Milton.P11.Sector
import Milton.P11.Jet

/-!
Near each face, the active Airy polynomial and the reference edge
profile agree in value up to order b² and in first derivatives up
to order b. Both comparisons use exact polynomial factorizations.
-/
noncomputable section
namespace Milton.P11
open Milton.Elastic
open scoped ContDiff

private def polyAxis : Axis → X 2 → ℝ := ![sectorA, sectorB (-1), sectorB 1]

private theorem polyAxis_smooth (i : Axis) : ContDiff ℝ ∞ (polyAxis i) := by
  change ContDiff ℝ ∞ (fun z => polyAxis i z)
  fin_cases i <;> simp [polyAxis,sectorA,sectorB,macroQuad,horiz,vert] <;> fun_prop

private theorem sector_choice (z : X 2) :
    ∃ i : Axis, sector z = polyAxis i ∧ ∀ j, |u j z| ≤ |u i z| := by
  unfold sector
  split_ifs with ha hb
  · refine ⟨0, rfl, ?_⟩
    have h := sq_le_sq.mpr ha
    intro j
    fin_cases j
    · exact le_rfl
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith [sq_nonneg (horiz z + vert z)]
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith [sq_nonneg (horiz z - vert z)]
  · refine ⟨2, rfl, ?_⟩
    have h := sq_le_sq.mpr (le_of_not_ge ha)
    intro j
    fin_cases j
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) (abs_nonneg (horiz z)),
        sq_abs (horiz z), abs_mul (horiz z) (vert z), abs_of_nonneg hb]
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith
    · exact le_rfl
  · refine ⟨1, rfl, ?_⟩
    have h := sq_le_sq.mpr (le_of_not_ge ha)
    intro j
    fin_cases j
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) (abs_nonneg (horiz z)),
        sq_abs (horiz z), abs_mul (horiz z) (vert z), abs_of_nonpos (le_of_not_ge hb)]
    · exact le_rfl
    · apply sq_le_sq.mp
      norm_num [u,ca,da]
      nlinarith

private def sectorFactor (ij : Axis × Axis) (z : X 2) : ℝ :=
  let x := horiz z
  let y := vert z
  let a := (3*x^2-2*x*y+y^2)/4
  let b := (3*x^2+2*x*y+y^2)/4
  let c := -x*y/2
  ![![0,a,b],![-a,0,c],![-b,-c,0]] ij.1 ij.2

private theorem sector_factor (ij : Axis × Axis) (z : X 2) :
    polyAxis ij.1 z - polyAxis ij.2 z =
      (u ij.1 z + u ij.2 z)^2 * sectorFactor ij z := by
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [polyAxis,sectorA,sectorB,sectorFactor,u,ca,da] <;> ring

private def edgeFactor (e : Face) (z : X 2) : ℝ :=
  (2*ca e.1*((u e.1 z)^2 + 2*dir e.2*u e.1 z - 3) +
    8*da e.1*(u e.1 z + 2*dir e.2)*v e.1 z)/16

private theorem edge_factor (e : Face) (z : X 2) :
    polyAxis e.1 z - baseEdge e z = (offset e z)^2 * edgeFactor e z := by
  rcases e with ⟨i,s⟩
  fin_cases i <;> cases s <;>
    norm_num [polyAxis,sectorA,sectorB,macroQuad,baseEdge,quartic,along,offset,edgeFactor,
      dir,u,v,ca,da] <;> ring

private theorem axes_near {b : ℝ} (hb : Small b) {e : Face} {z : X 2}
    (hz : z ∈ hex) (he : Near 9 b e z) {i : Axis} (hi : i ≠ e.1)
    (hm : |u e.1 z| ≤ |u i z|) : |u i z + u e.1 z| ≤ 9*b := by
  obtain ⟨k,hk⟩ := axes_sum i e.1 hi z
  have hki := abs_le.mp (hex_iff.mp hz k)
  have h₁ := abs_le.mp (hex_iff.mp hz i)
  have h₂ := abs_le.mp (hex_iff.mp hz e.1)
  have hd : 1-9*b ≤ |u e.1 z| := by
    have hu := le_abs_self (dir e.2 * u e.1 z)
    rw [abs_mul, abs_dir, one_mul] at hu
    unfold Near distFace at he
    linarith
  have h₀ := hd.trans hm
  rw [abs_le]
  rcases le_total 0 (u i z) with h|h <;> rcases le_total 0 (u e.1 z) with h'|h' <;>
    simp only [abs_of_nonneg,abs_of_nonpos,h,h'] at h₀ hd <;> constructor <;>
    linarith [hb.le]

theorem sector_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b, Small b → ∀ e z, z ∈ hex → Near 9 b e z →
      CloseAt b C (sector z) (baseEdge e) z := by
  obtain ⟨K,hK,h₁⟩ := close_square
    (fun ij : Axis × Axis => polyAxis ij.1) (fun ij => polyAxis ij.2)
    (fun ij z => u ij.1 z + u ij.2 z) sectorFactor
    (fun _ => polyAxis_smooth _) (fun _ => polyAxis_smooth _) (fun _ => by fun_prop)
    (fun ij => by
      change ContDiff ℝ ∞ (fun z => sectorFactor ij z)
      rcases ij with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [sectorFactor,horiz,vert] <;> fun_prop)
    sector_factor
  obtain ⟨M,hM,h₂⟩ := close_square (fun e : Face => polyAxis e.1) baseEdge offset edgeFactor
    (fun _ => polyAxis_smooth _) (fun _ => by unfold baseEdge quartic; fun_prop)
    offset_smooth (fun _ => by unfold edgeFactor; fun_prop) edge_factor
  refine ⟨K+M, by linarith, ?_⟩
  intro b hb e z hz he
  obtain ⟨i,hi,hm⟩ := sector_choice z
  rw [hi]
  refine CloseAt.trans (g := polyAxis e.1) ?_ (h₂ b hb e z hz (he.offset hz))
  by_cases h : i = e.1
  · rw [h]
    exact CloseAt.refl _ _ hb (by linarith)
  exact h₁ b hb (i,e.1) z hz (axes_near hb hz he h (hm e.1))

end Milton.P11

