import Milton.P4.Stationary
import Milton.Defs.P4
import Mathlib.Tactic.FieldSimp

/-!
Solenoidal fluxes certify the infimum in the prescribed scalar
treePower. All comparisons below apply even to anisotropic roots.
-/

noncomputable section
namespace Milton.P4.Tree

open Milton.Transport
open Milton.Transport.Tree

variable {a : T} {z : Ratio}

def k (z : Ratio) (a : T) (i : a.Leaf) : ℝ :=
  if a.label i then z.val else 1

theorem k_pos (z : Ratio) (a : T) (i : a.Leaf) : 0 < k z a i := by
  unfold k
  split
  · exact z.property
  · exact one_pos

theorem k_eq (z : Ratio) (a : T) (i : a.Leaf) :
    k z a i = 1 + (z.val-1)*a.chi i := by
  cases he : a.label i <;> simp [k, chi, he]

theorem phase_eq (z : Ratio) (a : T) (i : a.Leaf) (F : Load) :
    scalarPhase z.val (a.label i) F = k z a i * pair F F := by
  rw [pair_same]
  rfl

theorem phase_nonneg (z : Ratio) (lab : Bool) (F : Load) :
    0 ≤ scalarPhase z.val lab F := by
  have hz : 0 < z.val := z.property
  cases lab <;> simp only [scalarPhase, Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem power_eq (ha : a.Valid) {F : Load} {u : a.Leaf → Load}
    (hu : a.Compatible F u) (hs : Sol a (fun i => k z a i • u i)) :
    treePower a (scalarPhase z.val) F =
      a.avg (fun i => scalarPhase z.val (a.label i) (u i)) := by
  refine le_antisymm (treePower_le ha (phase_nonneg z) hu) ?_
  apply le_treePower
  intro v hv
  have hc : a.Compatible 0 (fun i => v i - u i) := by
    simpa only [sub_self] using hv.sub hu
  have hp := hs _ hc
  have hw (i : a.Leaf) :
      scalarPhase z.val (a.label i) (u i) +
        2 * pair (k z a i • u i) (v i - u i) ≤ scalarPhase z.val (a.label i) (v i) := by
    have h := mul_nonneg (k_pos z a i).le (pair_nonneg (v i - u i))
    simp only [phase_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub,
      LinearMap.sub_apply, pair_comm (v i) (u i)] at h ⊢
    linarith
  have h := avg_mono ha hw
  rwa [avg_add, avg_smul, hp, mul_zero, add_zero] at h

theorem power_min (ha : a.Valid) (z : Ratio) (F : Load) :
    ∃ u : a.Leaf → Load, a.Compatible F u ∧
      treePower a (scalarPhase z.val) F =
        a.avg (fun i => scalarPhase z.val (a.label i) (u i)) := by
  obtain ⟨u,hu,hs⟩ := solve ha (k_pos z a) F
  exact ⟨u, hu, power_eq ha hu hs⟩

theorem pair_basis (j : Fin 3) : pair (basisLoad j) (basisLoad j) = 1 := by
  rw [pair_same]
  simp [basisLoad, Pi.single_apply]

theorem power_upper (ha : a.Valid) (z : Ratio) (j : Fin 3) :
    treePower a (scalarPhase z.val) (basisLoad j) ≤ 1+(z.val-1)*a.frac := by
  refine (treePower_le ha (phase_nonneg z) (a.compatible_const (basisLoad j))).trans_eq ?_
  simp only [phase_eq, pair_basis, mul_one, k_eq, avg_add, avg_const, avg_smul, avg_chi]

theorem power_lower (ha : a.Valid) (z : Ratio) (j : Fin 3) :
    1 + (z.val-1)/z.val*a.frac ≤ treePower a (scalarPhase z.val) (basisLoad j) := by
  have hz : 0 < z.val := z.property
  apply le_treePower
  intro u hu
  have hx (i : a.Leaf) :
      2 * pair (basisLoad j) (u i) - 1 + (z.val-1)/z.val * a.chi i ≤
        scalarPhase z.val (a.label i) (u i) := by
    let c := k z a i
    have hc : 0 < c := k_pos _ _ _
    have h := mul_nonneg hc.le (pair_nonneg (u i - c⁻¹ • basisLoad j))
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      pair_comm (u i) (basisLoad j), pair_basis] at h
    have he : c⁻¹ = 1 - (z.val-1)/z.val*a.chi i := by
      dsimp [c]
      cases hq : a.label i <;> simp [k, chi, hq]
      field_simp
      ring
    rw [phase_eq]
    change _ ≤ c * _
    have h' : 2 * pair (basisLoad j) (u i) - c⁻¹ ≤ c * pair (u i) (u i) := by
      field_simp at h ⊢
      linarith
    rw [he] at h'
    linarith
  have h := avg_mono ha hx
  rw [avg_add, avg_sub, avg_smul, avg_smul, hu.avg_linear, pair_basis, avg_const, avg_chi] at h
  linarith

theorem reading_bounds (ha : a.Valid) (z : Ratio) :
    1 + (z.val-1)/z.val*a.frac ≤ reading a z ∧ reading a z ≤ 1+(z.val-1)*a.frac := by
  unfold reading
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => power_lower ha z j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => power_upper ha z j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith

theorem ordered_reading (ha : a.Valid) {u v : Ratio} (hu : 1 ≤ u.val)
    (huv : u.val ≤ v.val) :
    reading a u ≤ reading a v ∧ reading a v ≤ reading a u + (v.val - u.val) := by
  have hp : 0 < u.val := u.property
  have h1 : 1 ≤ v.val / u.val := (one_le_div hp).mpr huv
  have hle (j : Fin 3) :
      treePower a (scalarPhase u.val) (basisLoad j) ≤
      treePower a (scalarPhase v.val) (basisLoad j) := by
    obtain ⟨g,hg,he⟩ := power_min ha v (basisLoad j)
    rw [he]
    refine (treePower_le ha (phase_nonneg u) hg).trans (avg_mono ha ?_)
    intro i
    simp only [phase_eq]
    apply mul_le_mul_of_nonneg_right _ (pair_nonneg _)
    unfold k
    split <;> first | exact huv | exact le_rfl
  have hge (j : Fin 3) :
      treePower a (scalarPhase v.val) (basisLoad j) ≤
      v.val / u.val * treePower a (scalarPhase u.val) (basisLoad j) := by
    obtain ⟨g,hg,he⟩ := power_min ha u (basisLoad j)
    rw [he, ← avg_smul]
    refine (treePower_le ha (phase_nonneg v) hg).trans (avg_mono ha ?_)
    intro i
    rw [phase_eq, phase_eq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pair_nonneg _)
    unfold k
    split
    · rw [div_mul_cancel₀ _ hp.ne']
    · rwa [mul_one]
  constructor
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun j _ => hle j)) (by norm_num)
  · have hx : reading a v ≤ v.val / u.val * reading a u := by
      unfold reading
      rw [← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => hge j)) (by norm_num)
    have hs : reading a u ≤ u.val := by
      have hf := (frac_mem ha).2
      linarith [(reading_bounds ha u).2, mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hu)]
    apply hx.trans
    have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h1)
    rw [sub_mul _ 1 u.val, div_mul_cancel₀ _ hp.ne'] at h
    linarith

theorem reading_lipschitz (ha : a.Valid) {u v : Ratio} (hu : 1 ≤ u.val)
    (hv : 1 ≤ v.val) : |reading a u - reading a v| ≤ |u.val - v.val| := by
  rcases le_total u.val v.val with h|h
  · obtain ⟨h1,h2⟩ := ordered_reading ha hu h
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · obtain ⟨h1,h2⟩ := ordered_reading ha hv h
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

end Milton.P4.Tree
