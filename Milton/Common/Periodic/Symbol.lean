import Milton.Common.Periodic.Scalar
import Milton.P8.Jump

/-! A nonzero Fourier coefficient belongs to the same symbol as its
frequency. This holds with repetitions and with both k and −k present. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign} {F G : V d} {z y : Wave d}

def symbolSpace (σ : Sign) (ν : X d) : Submodule ℝ (V d) :=
  match σ with
  | .plus => Milton.P8.strainJump ν
  | .minus => (Milton.P8.strainJump ν)ᗮ

theorem mem_symbolSpace {ν : X d} :
    F ∈ symbolSpace σ ν ↔ symbol σ ν F := by
  cases σ
  · rfl
  · exact Milton.P8.mem_orthogonal_strainJump ν F

theorem symbolSpace_orthogonal (σ : Sign) (ν : X d) :
    (symbolSpace σ ν)ᗮ = symbolSpace σ.flip ν := by
  cases σ
  · rfl
  · exact Submodule.orthogonal_orthogonal _

theorem symbol_inner {ν : X d} (hF : symbol σ ν F) (hG : symbol σ.flip ν G) :
    ⟪F,G⟫_ℝ = 0 := by
  have hg := mem_symbolSpace.mpr hG
  rw [← symbolSpace_orthogonal, Submodule.mem_orthogonal] at hg
  exact hg _ (mem_symbolSpace.mpr hF)

theorem symbol_smul_iff {ν : X d} {r : ℝ} (hr : r ≠ 0) :
    symbol σ (r • ν) F ↔ symbol σ ν F := by
  rw [← mem_symbolSpace, ← mem_symbolSpace]
  cases σ <;> simp only [symbolSpace, Milton.P8.strainJump_smul ν hr]

theorem integrable_mode_smul (k : Frequency d) (b : Bool)
    (hz : Continuous z) : Integrable (fun t => mode k b t • z t) volume :=
  ((mode_continuous k b).smul hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Real Fourier coefficients at nonzero modes inherit the pointwise symbol. -/
theorem coefficient_symbol {k : Frequency d} (_hk : k ≠ 0) (b : Bool)
    (hz : z ∈ modes K σ) :
    symbol σ (frequency K k) (∫ t, mode k b t • z t) := by
  rw [← mem_symbolSpace]
  let U := symbolSpace σ (frequency K k)
  apply modes_induction (P := fun v => (∫ t, mode k b t • v t) ∈ U) hz
  · intro l c P _ hp
    simp_rw [smul_smul]
    rw [integral_smul_const]
    by_cases h₁ : k + l = 0
    · have hl : l = -k := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h₁)
      rw [hl, frequency_neg] at hp
      apply U.smul_mem
      exact mem_symbolSpace.mpr (by simpa only [neg_neg] using symbol_neg hp)
    by_cases h₂ : k - l = 0
    · rw [← sub_eq_zero.mp h₂] at hp
      exact U.smul_mem _ (mem_symbolSpace.mpr hp)
    rw [integral_mode_mul_zero h₁ h₂, zero_smul]
    exact U.zero_mem
  · simp
  · intro v w hv hw h₁ h₂
    simp only [Pi.add_apply, smul_add]
    rw [integral_add (integrable_mode_smul _ _ (modes_continuous hv))
      (integrable_mode_smul _ _ (modes_continuous hw))]
    exact U.add_mem h₁ h₂
  · intro r v _ hv
    simp only [Pi.smul_apply]
    have he (t : T d) : mode k b t • r • v t = r • mode k b t • v t :=
      smul_comm _ _ _
    simp_rw [he, integral_smul]
    exact U.smul_mem _ hv

theorem modes_inner_zero (hz : z ∈ modes K σ) (hy : y ∈ modes K σ.flip) :
    (∫ t, ⟪z t, y t⟫_ℝ) = 0 := by
  apply modes_induction (P := fun v => (∫ t, ⟪v t, y t⟫_ℝ) = 0) hz
  · intro k b F hk hF
    have he (t : T d) : ⟪mode k b t • F, y t⟫_ℝ = ⟪F, mode k b t • y t⟫_ℝ :=
      (real_inner_smul_left F (y t) (mode k b t)).trans
        (real_inner_smul_right F (y t) (mode k b t)).symm
    simp_rw [he]
    rw [integral_inner (integrable_mode_smul k b (modes_continuous hy))]
    exact symbol_inner hF (coefficient_symbol hk b hy)
  · simp
  · intro v w hv hw h₁ h₂
    have hi {u : Wave d} (h : u ∈ modes K σ) :
        Integrable (fun t => ⟪u t, y t⟫_ℝ) volume :=
      ((modes_continuous h).inner (modes_continuous hy)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [Pi.add_apply, inner_add_left]
    rw [integral_add (hi hv) (hi hw), h₁, h₂, zero_add]
  · intro r v _ hv
    simp only [Pi.smul_apply]
    simp_rw [show ∀ t, ⟪r • v t, y t⟫_ℝ = r * ⟪v t,y t⟫_ℝ from
      fun t => real_inner_smul_left (v t) (y t) r, integral_const_mul, hv, mul_zero]

end Milton.Bounds
