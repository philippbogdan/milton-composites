import Milton.P4.RealCut

/-!
A plane split. The projected i-th column is close to the rank one
projector onto the normal, multiplied by the centered indicator.
-/
noncomputable section
namespace Milton.P4
open Milton.P6 MeasureTheory Filter Set Matrix
open scoped Topology Classical Milton.P6

private theorem expand_field (v : Vec) (u : H) :
    vecField (fun j => (v j:ℂ)) u = ∑ j, (v j:ℂ) • axis j u := by
  rw [← sum_axis (vecField _ _)]
  exact Finset.sum_congr rfl fun i _ => map_smul (axis i) (v i : ℂ) u

private theorem transverse_sum {d v : Vec} (hv : d ⬝ᵥ v = 0) (u : H) (i : Fin 3) :
    (∑ j, (v j:ℂ) • ((d i:ℂ) • axis j u - (d j:ℂ) • axis i u)) =
      (d i:ℂ) • vecField (fun j => (v j:ℂ)) u := by
  have hv' : ∑ j, (v j:ℂ) * (d j:ℂ) = 0 := by
    have he : ∑ j, v j * d j = 0 := (dotProduct_comm v d).trans hv
    exact_mod_cast he
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hv',
    zero_smul, sub_zero, expand_field, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem PlaneTests.parallel {d v : Vec} {w : ℕ → H}
    (h : PlaneTests d w) (hd : d ≠ 0) (hv : d ⬝ᵥ v = 0) :
    Tendsto (fun n => G.starProjection (vecField (fun i => (v i:ℂ)) (w n))) atTop (𝓝 0) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  change d i ≠ 0 at hi
  have hc : (d i:ℂ) ≠ 0 := by exact_mod_cast hi
  have ht := tendsto_finsetSum Finset.univ (fun j _ => (h.tangent i j).const_smul (v j:ℂ))
  simp only [← map_smul, ← map_sum, smul_zero, Finset.sum_const_zero] at ht
  have hs := ht.const_smul (d i:ℂ)⁻¹
  rw [smul_zero] at hs
  refine hs.congr fun n => ?_
  simp only [map_smul]
  rw [transverse_sum hv (w n) i, map_smul, inv_smul_smul₀ hc]

theorem PlaneTests.column {d : Vec} {w : ℕ → H} (h : PlaneTests d w)
    (hd : d ⬝ᵥ d = 1) (i : Fin 3) :
    Tendsto (fun n => G.starProjection (axis i (w n)) -
      (d i:ℂ) • vecField (fun j => (d j:ℂ)) (w n)) atTop (𝓝 0) := by
  let v : Vec := Pi.single i 1 - d i • d
  have hv : d ⬝ᵥ v = 0 := by simp [v, dotProduct_sub, dotProduct_smul, hd]
  have hn : d ≠ 0 := by rintro rfl; simp at hd
  have eq (u : H) : vecField (fun j => (v j:ℂ)) u =
      axis i u - (d i:ℂ) • vecField (fun j => (d j:ℂ)) u := by
    apply PiLp.ext
    intro j
    change (v j:ℂ) • u = axis i u j - (d i:ℂ) • (d j:ℂ) • u
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, sub_smul, axis_apply, smul_smul]
    by_cases hj : j = i <;> simp [hj]
  have he := (h.parallel hn hv).sub (h.normal.const_smul (d i:ℂ))
  simp only [eq, map_sub, map_smul, Submodule.starProjection_orthogonal_val, smul_sub,
    smul_zero, sub_zero] at he
  simpa only [sub_sub_sub_cancel_right] using he

/-- A single direction may serve all three tangential columns. -/
theorem tangent_cut {S : Set T} (hS : MeasurableSet S) (V : Mat)
    (hV : ∃ d : Vec, d ≠ 0 ∧ d ᵥ* V = 0)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ⊆ S, MeasurableSet A ∧ volume.real A = θ * volume.real S ∧
      ∀ i : Fin 3, ‖G.starProjection (vecField (fun j => (V j i:ℂ))
        (mask A - (θ:ℂ) • mask S))‖ < ε := by
  obtain ⟨d,hd,hv⟩ := hV
  obtain ⟨A,hA,h⟩ := real_cuts hS d hd hθ (fun _ => 0) (integrable_zero _ _ _) hε
  have he : ∀ᶠ n in atTop, ∀ i, ‖G.starProjection (vecField (fun j => (V j i:ℂ))
        (jumpMask (A n) S θ))‖ < ε := by
    refine eventually_all.mpr fun i => ?_
    have ht := h.parallel (v := fun j => V j i) hd (congrFun hv i)
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨A n, (hA n).part, (hA n).meas, (hA n).mass, hn⟩

end Milton.P4
