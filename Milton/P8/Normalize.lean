import Milton.P8.RigidReadings
import Milton.P8.PatchMeasure

/-! Uniform spatial scaling preserves all axial readings. Normalize a
common period lattice to volume one before constructing the framework. -/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic MeasureTheory Set
open scoped Pointwise ENNReal

variable {d : ℕ} {a : ℝ}

def scaleLattice (L : Lattice d) (ha : 0 < a) : Lattice d where
  toFun x := a • L x
  invFun x := L.symm (a⁻¹ • x)
  map_add' x y := by rw [map_add,smul_add]
  map_smul' t x := by
    change a • L (t • x) = t • a • L x
    rw [map_smul,smul_comm]
  left_inv x := by simp only [inv_smul_smul₀ ha.ne',L.symm_apply_apply]
  right_inv x := by simp only [L.apply_symm_apply,smul_inv_smul₀ ha.ne']
  continuous_toFun := L.continuous.const_smul a
  continuous_invFun := L.symm.continuous.comp (continuous_id.const_smul a⁻¹)

@[simp] theorem scaleLattice_apply (L : Lattice d) (ha : 0 < a) (x : X d) :
    scaleLattice L ha x = a • L x := rfl

@[simp] theorem scaleLattice_symm (L : Lattice d) (ha : 0 < a) (x : X d) :
    (scaleLattice L ha).symm x = L.symm (a⁻¹ • x) := rfl

theorem scaleLattice_volume (L : Lattice d) (ha : 0 < a) (S : Set (X d)) :
    volume (scaleLattice L ha '' S) = ENNReal.ofReal (a^d) * volume (L '' S) := by
  have he : scaleLattice L ha '' S = a • (L '' S) := by
    change scaleLattice L ha '' S = (fun x => a • x) '' (L '' S)
    rw [image_image]
    rfl
  rw [he,Measure.addHaar_smul_of_nonneg _ ha.le]
  simp [X]

private theorem exists_scale [NeZero d] (V : ℝ) (hV : 0 < V) :
    ∃ a : ℝ, 0 < a ∧ a^d = V⁻¹ := by
  let b := max 1 V⁻¹
  have hb : 1 ≤ b := le_max_left _ _
  have hm : V⁻¹ ≤ b^d := (le_max_right _ _).trans (le_self_pow₀ hb (NeZero.ne d))
  have hc : Continuous (fun x : ℝ => x^d) := continuous_id.pow d
  have hr : V⁻¹ ∈ Icc ((0:ℝ)^d) (b^d) := by
    rw [zero_pow (NeZero.ne d)]
    exact ⟨(inv_pos.mpr hV).le,hm⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (zero_le_one.trans hb) hc.continuousOn hr
  refine ⟨a,ha.1.lt_of_ne ?_,he⟩
  intro hz
  change a^d = V⁻¹ at he
  rw [← hz,zero_pow (NeZero.ne d)] at he
  exact (inv_pos.mpr hV).ne he

theorem normalize_lattice [NeZero d] (L : Lattice d) :
    ∃ (a : ℝ) (ha : 0 < a),
      volume (scaleLattice L ha '' Icc (0 : X d) (fun _ => 1)) = 1 := by
  obtain ⟨a,ha,he⟩ := exists_scale (d := d) _ (measureReal_openPeriod_pos L)
  refine ⟨a,ha,?_⟩
  change volume (scaleLattice L ha '' closedCube d) = 1
  rw [scaleLattice_volume,volume_openPeriod_image,volume_closedCube,mul_one]
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _),he]
  exact inv_mul_cancel₀ (measureReal_openPeriod_pos L).ne'

private theorem stretch_scale (H : V d) (a : ℝ) (x : X d) :
    stretch H (a • x) = a • stretch H x := by
  funext i
  simp [stretch,Finset.mul_sum,mul_left_comm]

theorem Fits.rescale {L L' : Lattice d} {E : Finset (Dir d)}
    {b : Dir d → X d} {H : V d} (h : Fits L E b H)
    (he : ∀ x, L' x = a • L x) : Fits L' E b H := by
  obtain ⟨Ω,hΩ,hf⟩ := h
  refine ⟨Ω,hΩ,?_⟩
  intro i hi
  rw [he,he,stretch_scale,map_smul,← smul_sub,smul_dotProduct,dotProduct_smul,
    hf i hi,smul_zero,smul_zero]

theorem fits_scaleLattice (L : Lattice d) (ha : 0 < a) (E : Finset (Dir d))
    (b : Dir d → X d) (H : V d) : Fits (scaleLattice L ha) E b H ↔ Fits L E b H := by
  refine ⟨fun h => h.rescale (a := a⁻¹) ?_,fun h => h.rescale (scaleLattice_apply L ha)⟩
  intro x
  rw [scaleLattice_apply,inv_smul_smul₀ ha.ne']

theorem Readings.normalized [NeZero d] {R : Submodule ℝ (V d)} (h : Readings R) :
    ∃ (k : ℕ) (L : Lattice d) (E : Fin k → Finset (Dir d))
      (b : Fin k → Dir d → X d), volume (L '' Icc (0 : X d) (fun _ => 1)) = 1 ∧
      (d = 2 → k = 1) ∧ (∀ h, ∀ i ∈ E h, b h i (axis i) ≠ 0) ∧
      ∀ H, H ∈ R ↔ ∀ h, Fits L (E h) (b h) H := by
  obtain ⟨k,L,E,b,hk,hb,hf⟩ := h
  obtain ⟨a,ha,hvol⟩ := normalize_lattice L
  refine ⟨k,scaleLattice L ha,E,b,hvol,hk,hb,fun H => ?_⟩
  simp only [fits_scaleLattice,hf]

end Milton.P8.Rigid
