import Milton.P9.BarChange
import Milton.P8.PatchMeasure

/-! Integrals on each bar scale by rᵈ times a fixed change of
coordinates. Bounding the image of the unit cube suffices for uniform
estimates over a bounded family of slopes. -/

noncomputable section
namespace Milton.P9.Bar
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped Pointwise ENNReal

variable {d : ℕ} (q : Bar d)

def factor : ℝ := q.r^d * volume.real (openPeriod q.basisChange)

theorem factor_pos : 0 < q.factor :=
  mul_pos (pow_pos q.pos _) (measureReal_openPeriod_pos _)

theorem volume_point (S : Set (X d)) :
    volume (q.point '' S) =
      (ENNReal.ofReal (q.r ^ d) * volume (openPeriod q.basisChange)) * volume S := by
  have he : q.point '' S = (fun x => q.center + x) '' (q.r • (q.basisChange '' S)) := by
    change _ = (fun x => q.center + x) '' ((fun x => q.r • x) '' (q.basisChange '' S))
    rw [image_image,image_image]
    simp only [q.basisChange_apply]
    rfl
  have ht : MeasurableEmbedding (fun x => q.center + x) :=
    (Homeomorph.addLeft q.center).measurableEmbedding
  rw [he]
  conv_lhs => rw [← map_add_left_eq_self volume q.center,ht.map_apply,
    preimage_image_eq _ ht.injective]
  rw [Measure.addHaar_smul_of_nonneg _ q.pos.le, volume_openPeriod_image, mul_assoc]
  simp [X]

theorem setIntegral_point (J : Set (X d)) (f : X d → ℝ) :
    (∫ x in q.point '' J, f x) = q.factor * ∫ z in J, f (q.point z) := by
  have ht : MeasurableEmbedding q.point := q.homeo.measurableEmbedding
  have he : volume.restrict (q.point '' J) =
      (ENNReal.ofReal (q.r ^ d) * volume (openPeriod q.basisChange)) •
        Measure.map q.point (volume.restrict J) := by
    ext s hs
    have hi : q.point '' (q.point ⁻¹' s ∩ J) = s ∩ q.point '' J := by
      rw [image_inter ht.injective,image_preimage_eq _ (show Function.Surjective q.point from
        q.homeo.surjective)]
    rw [Measure.restrict_apply hs,smul_apply,smul_eq_mul,ht.map_apply,
      Measure.restrict_apply (ht.measurable hs),← hi, q.volume_point]
  rw [he,integral_smul_measure,ht.integral_map,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg q.pos.le _),smul_eq_mul]
  rfl

theorem integral_point (f : X d → ℝ) :
    (∫ x, f x) = q.factor * ∫ z, f (q.point z) := by
  have hu : q.point '' univ = univ := image_univ_of_surjective q.homeo.surjective
  simpa only [hu,Measure.restrict_univ] using q.setIntegral_point univ f

theorem shear_volume_bound (d : ℕ) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Bar d, ‖q.b‖ ≤ b →
      volume.real (openPeriod q.basisChange) ≤ M := by
  let T (i : Fin d) := fun p : X d × X d => p.2 + p.2 i • (p.1 - Pi.single i 1)
  let D := Metric.closedBall (0 : X d) b ×ˢ closedCube d
  let K := ⋃ i, T i '' D
  have hc (i : Fin d) : Continuous (T i) := by unfold T; fun_prop
  have hD : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_closedCube _)
  have hK : IsCompact K := isCompact_iUnion (fun i => hD.image (hc i))
  refine ⟨volume.real K,measureReal_nonneg,fun q hq =>
    measureReal_mono ?_ hK.measure_lt_top.ne⟩
  rintro _ ⟨z,hz,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨q.i,(q.b,z),⟨?_,openCube_subset d hz⟩,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hq
  · rw [q.basisChange_apply]
    rfl

end Milton.P9.Bar
