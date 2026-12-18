import Milton.P9.NodeSupport
import Milton.P9.RectangleArea

/-!
The frontier of the closed mesh is covered by at most d(8+2N)
coordinate slices of the normalized box. At N = 2^n this gives a uniform
constant times 2^n for its (d−1)-dimensional Hausdorff measure.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set
open scoped ENNReal

theorem mesh_area (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (n : ℕ) (u v : Fin (2^n) → ℝ) (w : ℝ), 0 ≤ w →
      Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (mesh i u v w)) ≤
        ENNReal.ofReal (C * 2^n) := by
  obtain ⟨A,hA,hs⟩ := slice_area d
  refine ⟨A * 10 * d,by positivity,fun i n u v w hw => ?_⟩
  let μ : Measure (X d) := Measure.hausdorffMeasure ((d:ℝ)-1)
  let D := A * (Fintype.card (FaceIndex (2^n)) : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hk (k : Fin d) : μ (⋃ z : FaceIndex (2^n),
      {x ∈ barBox d | x (faceData i k u v w z).1 = (faceData i k u v w z).2}) ≤
      ENNReal.ofReal D :=
    measure_iUnion_const μ _ hA.le fun z => hs (faceData i k u v w z).1 (faceData i k u v w z).2
  refine (measure_mono (mesh_faces hw)).trans
    ((measure_iUnion_const μ _ hD hk).trans (ENNReal.ofReal_le_ofReal ?_))
  have hc : (Fintype.card (FaceIndex (2^n)) : ℝ) ≤ 10 * 2^n := by
    simp only [FaceIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    have hge : 0 < (2:ℕ)^n := by positivity
    exact_mod_cast (show 8 + 2^n * 2 ≤ 10 * 2^n from by omega)
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hA.le)
    (Nat.cast_nonneg d)).trans_eq (by ring)

end Milton.P9.Branch.Cell
