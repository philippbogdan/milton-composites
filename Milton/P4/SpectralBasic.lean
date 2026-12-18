import Milton.P4.Spectrum

/-! Spectral coordinates for a fixed real orthonormal frame. -/

noncomputable section
namespace Milton.P4.Patch

open Matrix
open scoped Matrix.Norms.Frobenius

variable {d : Fin 3 → Vec} {g h : Vec}

theorem Frame.ne_zero (hd : Frame d) (i : Fin 3) : d i ≠ 0 := by
  intro he
  have h := hd i i
  simp [he] at h

theorem spectral_zero (d : Fin 3 → Vec) : spectral d 0 = 0 := by
  simp [spectral]

theorem spectral_add (d : Fin 3 → Vec) (g h : Vec) :
    spectral d (g + h) = spectral d g + spectral d h := by
  simp only [spectral, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem spectral_sub (d : Fin 3 → Vec) (g h : Vec) :
    spectral d (g - h) = spectral d g - spectral d h := by
  simp only [spectral, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem spectral_smul (d : Fin 3 → Vec) (c : ℝ) (g : Vec) :
    spectral d (c • g) = c • spectral d g := by
  simp only [spectral, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem spectral_isSymm (d : Fin 3 → Vec) (g : Vec) :
    (spectral d g).IsSymm := by
  simp only [IsSymm, spectral, transpose_sum, transpose_smul, transpose_vecMulVec]

theorem spectral_vecMul (hd : Frame d) (g : Vec) (i : Fin 3) :
    d i ᵥ* spectral d g = g i • d i := by
  simp only [spectral, Matrix.vecMul_sum, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec]
  rw [Finset.sum_eq_single i]
  · simp [hd i i]
  · intro j _ hj
    simp [hd i j, Ne.symm hj]
  · simp

theorem spectral_mul (hd : Frame d) (g h : Vec) :
    spectral d g * spectral d h = spectral d (g * h) := by
  conv_lhs => lhs; unfold spectral
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, Matrix.vecMulVec_mul, spectral_vecMul hd, Matrix.vecMulVec_smul,
    Pi.mul_apply, mul_smul]

theorem spectral_trace (hd : Frame d) (g : Vec) :
    (spectral d g).trace = ∑ i, g i := by
  simp only [spectral, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_vecMulVec]
  apply Finset.sum_congr rfl
  intro i _
  simp [hd i i]

theorem spectral_area (hd : Frame d) (g : Vec) :
    area (spectral d g) = g 0 * (g 1 + g 2) + g 1 * g 2 := by
  simp only [area, spectral_mul hd, spectral_trace hd, Pi.mul_apply, Fin.sum_univ_three]
  ring

theorem spectral_posSemidef (d : Fin 3 → Vec) (hg : ∀ i, 0 ≤ g i) :
    (spectral d g).PosSemidef := by
  have h (i : Fin 3) : (g i • vecMulVec (d i) (d i)).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr ?_, ?_⟩
    · simp only [IsSymm, transpose_smul, transpose_vecMulVec]
    intro x
    rw [star_trivial, ← vecMul_transpose, transpose_smul, transpose_vecMulVec,
      vecMul_smul, vecMul_vecMulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_nonneg (hg i) (mul_self_nonneg _)
  rw [spectral, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Milton.P4.Patch
