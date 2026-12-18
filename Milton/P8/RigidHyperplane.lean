import Milton.P8.RigidQuadratic
import Milton.P8.RigidPlanes
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
Planar hyperplane. There are two coordinate bars, with a common hub.
The off-diagonal entry of the transformed forbidden reading allows
a spin solving the first equation. Their sum gives the second.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic
open scoped InnerProductSpace

def planarSpin (r : ℝ) : X 2 →ₗ[ℝ] X 2 where
  toFun x := ![-r*x 1, r*x 0]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' := by
    intro a x
    ext i
    fin_cases i <;> simp <;> ring

theorem planarSpin_skew (r : ℝ) (x : X 2) :
    dotProduct x (planarSpin r x) = 0 := by
  simp [planarSpin, dotProduct, Fin.sum_univ_two]
  ring

theorem planarSpin_coeff (r : ℝ) (b : X 2) :
    dotProduct b (planarSpin r (ev 0)) = b 1 * r := by
  simp [planarSpin, dotProduct, Fin.sum_univ_two, ev]

theorem one_hub {R : Submodule ℝ (V 2)} (L : Lattice 2) (E : Finset (Dir 2))
    (b : Dir 2 → X 2) (hb : ∀ i ∈ E, b i (axis i) ≠ 0)
    (h : ∀ H, H ∈ R ↔ Fits L E b H) : Readings R := by
  refine ⟨1,L,fun _ => E,fun _ => b,fun _ => rfl,fun _ => hb,fun H => ?_⟩
  exact ⟨fun hm _ => (h H).mp hm,fun hm => (h H).mpr (hm 0)⟩

def planarEdges : Finset (Dir 2) := {some 0,some 1}

theorem planar_sum (L : Lattice 2) (e H : V 2) {A : X 2 →L[ℝ] X 2} (hA : Spin A) :
    reading L H A (column L e 0) (ev 0) + reading L H A (column L e 1) (ev 1) =
    ⟪e,H⟫_ℝ := by
  have h := sum_readings L e H 0 hA
  have hz : reading L H A 0 (step none) = 0 := by simp [reading]
  simpa only [Fin.sum_univ_two, bars, sub_zero, hz, add_zero] using h

theorem planar_fits (L : Lattice 2) (e H : V 2) (he : column L e 0 1 ≠ 0) :
    Fits L planarEdges (bars L e 0) H ↔ ⟪e,H⟫_ℝ = 0 := by
  constructor
  · rintro ⟨A,hA,h⟩
    have h₀ : reading L H A (column L e 0) (ev 0) = 0 := by
      simpa only [reading,bars,sub_zero,step,ev] using h (some 0) (by simp [planarEdges])
    have h₁ : reading L H A (column L e 1) (ev 1) = 0 := by
      simpa only [reading,bars,sub_zero,step,ev] using h (some 1) (by simp [planarEdges])
    rw [← planar_sum L e H hA,h₀,h₁,zero_add]
  · intro hh
    let r := imposed L H (column L e 0) (ev 0) / column L e 0 1
    let A := spinTransfer L (planarSpin r)
    have hA := spinTransfer_spin L (planarSpin r) (planarSpin_skew r)
    have h₀ : reading L H A (column L e 0) (ev 0) = 0 := by
      rw [reading_transfer,planarSpin_coeff,show column L e 0 1 * r = _ from
        mul_div_cancel₀ (imposed L H (column L e 0) (ev 0)) he,sub_self]
    have h₁ := planar_sum L e H hA
    rw [h₀,zero_add,hh] at h₁
    refine ⟨A,hA,?_⟩
    intro i hi
    simp only [planarEdges, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [reading,bars,sub_zero,step,ev] using h₀
    · simpa only [reading,bars,sub_zero,step,ev] using h₁

theorem readings_hyperplane {e : V 2} (he : e ≠ 0) :
    Readings (Submodule.span ℝ {e})ᗮ := by
  obtain ⟨L,hL⟩ := lattice_plane he
  apply one_hub L planarEdges (bars L e 0)
  · intro i hi
    simp only [planarEdges, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa [bars,axis] using hL 0 0
    · simpa [bars,axis] using hL 1 1
  · intro H
    rw [planar_fits L e H (hL 0 1), Submodule.mem_orthogonal_singleton_iff_inner_right]

end Milton.P8.Rigid.Algebra
