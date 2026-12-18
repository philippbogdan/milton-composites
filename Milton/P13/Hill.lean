import Milton.Common.LayerTest
import Milton.P13.Swap

/-!
Hill attainment for either sign. Preserve a given hydrostatic energy and
minimize the norm of its response. A proper rotation diagonalizes that
response. Averaging against a transposed pair of principal directions is
an exact two-child test. Minimality forces all three entries to coincide.
-/
noncomputable section
namespace Milton.P13

open Milton.Bounds Milton.Elastic Milton.P8 Set
open scoped InnerProductSpace Matrix

variable {P : Set (Pair 3)} {p u : Pair 3} {R : Mat 3}

private def col (σ : Sign) (p : Pair 3) : V 3 := pick p σ (hydro 3)

private theorem col_turn (σ : Sign) (hR : rotation R) (p : Pair 3) :
    col σ (turnPair Rᵀ hR.transpose p) = pullback R (col σ p) := by
  rw [col, pick_turnPair, turn_apply, Matrix.transpose_transpose, hR.transpose.hydro_pullback]
  rfl

private theorem mid_rigid {x y : V 3} (hxy : ‖y‖ = ‖x‖)
    (hm : ‖x‖^2 ≤ ‖(1/2:ℝ) • x + (1-(1/2:ℝ)) • y‖^2) : x = y := by
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num, ← smul_add, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ (1/2:ℝ) by norm_num), mul_pow, norm_add_sq_real, hxy] at hm
  have h : ‖x - y‖^2 ≤ 0 := by
    rw [norm_sub_sq_real, hxy]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

private theorem col_eq_of_min (hi : ∀ p ∈ P, inverses p.1 p.2) (hm : mixable P)
    (σ : Sign) (hp : p ∈ P)
    (hmin : ∀ m ∈ P, bulkRead σ m = bulkRead σ p → ‖col σ p‖^2 ≤ ‖col σ m‖^2)
    (hu : u ∈ P) (hbulk : bulkRead σ u = bulkRead σ p)
    (hnorm : ‖col σ u‖ = ‖col σ p‖)
    {k : Frequency 3} (hk : k ≠ 0)
    (hj : symbol σ.flip (frequency (cube 3) k) (col σ p - col σ u)) :
    col σ p = col σ u := by
  obtain ⟨m,hmem,hl⟩ := hm p hp u hu k hk (1/2) ⟨by norm_num,by norm_num⟩
  have he : col σ m = (1/2:ℝ) • col σ p + (1-(1/2:ℝ)) • col σ u :=
    hl.saturated (hi p hp) (hi u hu) (hi m hmem) σ (hydro 3) hj
  have hbm : bulkRead σ m = bulkRead σ p := by
    change ⟪hydro 3,col σ m⟫_ℝ = ⟪hydro 3,col σ p⟫_ℝ
    change ⟪hydro 3,col σ u⟫_ℝ = ⟪hydro 3,col σ p⟫_ℝ at hbulk
    rw [he, inner_add_right, v_inner_smul_right, v_inner_smul_right, hbulk]
    ring
  apply mid_rigid hnorm
  rw [← he]
  exact hmin m hmem hbm

/-- Every attainable signed energy in the spherical direction admits
a member for which that direction is itself an eigenvector. -/
theorem hill_eigen (hc : IsCompact P) (hi : ∀ p ∈ P, inverses p.1 p.2)
    (hr : rotationStable P) (hm : mixable P) (hp : p ∈ P) (σ : Sign) :
    ∃ u ∈ P, pick u σ (hydro 3) = bulkRead σ p • hydro 3 := by
  let D := {u | u ∈ P ∧ bulkRead σ u = bulkRead σ p}
  have hD : IsCompact D :=
    hc.inter_right (isClosed_eq (continuous_bulkRead σ) continuous_const)
  have hcont : Continuous (fun u => ‖col σ u‖^2) :=
    ((continuous_pick σ).clm_apply continuous_const).norm.pow 2
  obtain ⟨q,⟨hq,hbq⟩,hmin⟩ := hD.exists_isMinOn ⟨p,hp,rfl⟩ hcont.continuousOn
  obtain ⟨R,hR,x,hx⟩ := rotation_diagonal (by decide : 0 < 3) (col σ q)
  let u := turnPair Rᵀ hR.transpose q
  have hu : u ∈ P := hr q hq _ _
  have hbu : bulkRead σ u = bulkRead σ p := (bulkRead_turn hR.transpose σ q).trans hbq
  have hcu : col σ u = diagV x := (col_turn σ hR q).trans hx
  have hmin' (m) (hmem : m ∈ P) (hbm : bulkRead σ m = bulkRead σ u) :
      ‖col σ u‖^2 ≤ ‖col σ m‖^2 := by
    rw [show col σ u = _ from col_turn σ hR q, hR.norm_pullback]
    exact hmin (show m ∈ D from ⟨hmem,hbm.trans hbu⟩)
  have hsame (i j : Fin 3) : x i = x j := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨U,hU,hswap⟩ := rotation_perm (by decide : 0 < 3) (Equiv.swap i j)
    let v := turnPair Uᵀ hU.transpose u
    have hv : v ∈ P := hr u hu _ _
    have hbv : bulkRead σ v = bulkRead σ u := bulkRead_turn hU.transpose σ u
    have hnv : ‖col σ v‖ = ‖col σ u‖ := by rw [show col σ v = _ from col_turn σ hU u,
      hU.norm_pullback]
    have hcv : col σ v = diagV (x ∘ Equiv.swap i j) := by
      rw [show col σ v = _ from col_turn σ hU u, hcu, hswap]
    obtain ⟨k,hk,hj⟩ := swap_symbol x i j hij σ.flip
    rw [← hcu, ← hcv] at hj
    have he := col_eq_of_min hi hm σ hu hmin' hv hbv hnv hk hj
    rw [hcu,hcv] at he
    have he' := congrArg (fun F => mat F i i) he
    simpa using he'
  obtain ⟨a,ha⟩ := diagV_eq_hydro (by decide : 0 < 3) hsame
  have hcol : pick u σ (hydro 3) = a • hydro 3 := hcu.trans ha
  have he : bulkRead σ u = a := quad_eigen hcol (hydro_unit (by decide))
  exact ⟨u,hu,by rw [← hbu, he]; exact hcol⟩

end Milton.P13
