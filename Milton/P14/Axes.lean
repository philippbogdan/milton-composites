import Milton.Common.CoatSum
import Milton.P14.Normal
import Milton.P14.Shift
import Milton.P14.Singular

/-!
For a hydrostatic core field the spherical second moment suffices. Equal
weights on the coordinate axes give that moment in either dimension.
-/

noncomputable section
namespace Milton.P14

open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8 Set

variable {d : ℕ} {κ μ f z x : ℝ} {n : X d}

def axisFreq (i : Fin d) : Frequency d := fun j => if i = j then 1 else 0

theorem axisFreq_ne (i : Fin d) : axisFreq i ≠ 0 := by
  intro he
  simpa [axisFreq] using congrFun he i

theorem axisFreq_apply (i j : Fin d) :
    frequency (cube d) (axisFreq i) j = if i = j then 1 else 0 := by
  simp [frequency, cube, axisFreq]

theorem axisFreq_unit (i : Fin d) : unitNormal (frequency (cube d) (axisFreq i)) := by
  simp [unitNormal, axisFreq_apply, ite_pow]

theorem normalLoad_eq_dyad (i : Fin d) :
    normalLoad i = normalDyad (frequency (cube d) (axisFreq i)) := by
  apply mat_injective
  ext j k
  rw [normalLoad, mat_diagV, Matrix.diagonal_apply, mat_apply, normalDyad_apply,
    axisFreq_apply, axisFreq_apply]
  split_ifs <;> grind

theorem normalLoad_sum (d : ℕ) : ∑ i : Fin d, normalLoad i = eye d := by
  have h := diagV_sum (fun _ : Fin d => (1:ℝ))
  change eye d = _ at h
  simpa using h.symm

theorem normal_balance (hd : 0 < d) (hn : unitNormal n)
    (he : x * (κ + bulkShift d μ) = z) :
    z • eye d - iso d κ μ (x • normalDyad n) =
      (x * (2 * μ)) • (eye d - normalDyad n) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hb : κ + bulkShift d μ = 2*μ + (κ - 2*μ / d) := by
    rw [bulkShift]
    field_simp
    ring
  rw [← he, hb, map_smul, iso_apply, trace_normalDyad hn, mul_one]
  module

theorem axis_strain (i : Fin d) (x : ℝ) :
    symbol .plus (frequency (cube d) (axisFreq i)) (x • normalLoad i) := by
  rw [← mem_symbolSpace, normalLoad_eq_dyad]
  exact Submodule.smul_mem _ _ (normalDyad_jump _)

theorem axis_stress (hd : 0 < d) (i : Fin d)
    (he : x * (κ + bulkShift d μ) = z) :
    symbol .minus (frequency (cube d) (axisFreq i))
      (z • eye d - iso d κ μ (x • normalLoad i)) := by
  rw [← mem_symbolSpace, normalLoad_eq_dyad, normal_balance hd (axisFreq_unit i) he]
  exact Submodule.smul_mem _ _ (tangential_jump (axisFreq_unit i))

theorem axis_weight (hd : 0 < d) : ∑ _ : Fin d, (d : ℝ)⁻¹ = 1 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd']

variable {κ₁ μ₁ κ₂ μ₂ : ℝ} {P : ℝ → Set (Pair d)}

theorem hydro_coating (hd : 2 ≤ d) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    (hs : LayerSteps P (localPair d κ₂ μ₂))
    (hi : ∀ r, ∀ p ∈ P r, inverses p.1 p.2)
    (ha : localPair d κ₁ μ₁ ∈ P 1) :
    ∃ p ∈ P f, p.1 (eye d) = (d * shifted f κ₁ κ₂ (bulkShift d μ₂)) • eye d := by
  have hd₀ : 0 < d := by omega
  have hd' : (d : ℝ) ≠ 0 := by positivity
  let s := bulkShift d μ₂
  have hs' : 0 < s := bulkShift_pos hd hμ₂
  let z := (d : ℝ)*(κ₁-κ₂)
  let x := z/(κ₂+s)
  have hx : x*(κ₂+s) = z := div_mul_cancel₀ _ (add_pos hk₂ hs').ne'
  let a := localPair d κ₁ μ₁
  let b := localPair d κ₂ μ₂
  have ha' : a.1 (eye d) = b.1 (eye d) + z • eye d := by
    change law d (d*κ₁) (2*μ₁) (eye d) = law d (d*κ₂) (2*μ₂) (eye d) + _
    rw [law_apply_eye hd₀, law_apply_eye hd₀]
    unfold z
    module
  have hZ (i : Fin d) :
      symbol .minus (frequency (cube d) (axisFreq i)) (z • eye d - b.1 (x • normalLoad i)) := by
    change symbol _ _ (_ - law d (d*κ₂) (2*μ₂) _)
    rw [law_iso hd₀]
    exact axis_stress hd₀ i hx
  obtain ⟨p,hp,he⟩ := coat_sum hs hi ha (local_inverses hd₀ hk₂ hμ₂) hf
    (c := fun _ : Fin d => (d : ℝ)⁻¹) (fun _ => by positivity) (axis_weight hd₀)
    axisFreq_ne (fun _ : Unit => eye d) (fun _ => z • eye d)
    (fun i _ => x • normalLoad i) (fun _ => ha') (fun i _ => axis_strain i x) (fun i _ => hZ i)
  refine ⟨p,hp.mem,?_⟩
  let r := 1 + (1-f)*(κ₁-κ₂)/(κ₂+s)
  have hr : 0 < r := host_factor_pos hf hk₁ hk₂ hs'
  have hein : eye d + (1-f) • (∑ i : Fin d, (d : ℝ)⁻¹ • x • normalLoad i) = r • eye d := by
    rw [← Finset.smul_sum, ← Finset.smul_sum, normalLoad_sum, smul_smul, smul_smul]
    have hc : (1-f)*(d : ℝ)⁻¹*x = r-1 := by
      unfold r x z
      field_simp
      ring
    rw [hc]
    module
  have h := he ()
  dsimp only at h
  rw [hein, map_smul, map_smul,
    show (localPair d κ₂ μ₂).1 = law d (d*κ₂) (2*μ₂) from rfl, law_apply_eye hd₀] at h
  apply smul_right_injective (V d) hr.ne'
  dsimp only
  rw [h, smul_smul, smul_smul, smul_smul, ← add_smul, shifted_host hf hk₁ hk₂ hs']
  change (r*(d*κ₂) + f*z) • eye d = (r*(d*(κ₂ + f*(κ₁-κ₂)/r))) • eye d
  congr 1
  unfold z
  field_simp

end Milton.P14
