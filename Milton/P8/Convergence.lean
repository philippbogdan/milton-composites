import Milton.P8.Regression
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Finite readouts suffice for tensor limits on a common sequence.
All topologies here are those of the normed spaces in the cell definition. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology
open scoped InnerProductSpace

variable {d n : ℕ} {A B : Tensor d} {ι : Type*} {l : Filter ι} {U : ι → Tensor d}

def entries (b : OrthonormalBasis (Fin n) ℝ (V d)) :
    Tensor d →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun T i j := ⟪b i, T (b j)⟫_ℝ
  map_add' S T := by
    funext i j
    exact inner_add_right (b i) (S (b j)) (T (b j))
  map_smul' a T := by
    funext i j
    exact v_inner_smul_right (b i) (T (b j)) a

theorem entries_injective (b : OrthonormalBasis (Fin n) ℝ (V d)) :
    Function.Injective (entries b) := by
  intro S T h
  apply tensor_ext_basis b
  intro j
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact congrFun (congrFun h i) j

theorem tendsto_of_basis_entry (b : OrthonormalBasis (Fin n) ℝ (V d))
    (h : ∀ i j, Tendsto (fun k => ⟪b i, U k (b j)⟫_ℝ) l (𝓝 ⟪b i, A (b j)⟫_ℝ)) :
    Tendsto U l (𝓝 A) := by
  have he := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (entries_injective b))
  apply he.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

theorem tendsto_of_basis_quad (b : OrthonormalBasis (Fin n) ℝ (V d))
    (ha : selfAdj A) (hu : ∀ k, selfAdj (U k))
    (hb : ∀ i, Tendsto (fun k => quad (U k) (b i)) l (𝓝 (quad A (b i))))
    (hs : ∀ i j, Tendsto (fun k => quad (U k) (b i + b j)) l (𝓝 (quad A (b i + b j)))) :
    Tendsto U l (𝓝 A) := by
  apply tendsto_of_basis_entry b
  intro i j
  have h := (((hs i j).sub (hb i)).sub (hb j)).div_const 2
  rw [polarize ha]
  exact h.congr' (Eventually.of_forall fun k => (polarize (hu k) (b i) (b j)).symm)

theorem tendsto_of_quad (ha : selfAdj A) (hu : ∀ k, selfAdj (U k))
    (h : ∀ x, Tendsto (fun k => quad (U k) x) l (𝓝 (quad A x))) :
    Tendsto U l (𝓝 A) :=
  tendsto_of_basis_quad (stdOrthonormalBasis ℝ (V d)) ha hu
    (fun _ => h _) (fun _ _ => h _)

/-- A list covering the basis readings and all pair sums. Extra duplicate
readings keep the index set simple. -/
abbrev ProbeIndex (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def probe (b : OrthonormalBasis (Fin n) ℝ (V d)) :
    Fin (Fintype.card (ProbeIndex n)) → V d :=
  fun k => Sum.elim b (fun ij => b ij.1 + b ij.2) ((Fintype.equivFin (ProbeIndex n)).symm k)

theorem tendsto_of_probe (b : OrthonormalBasis (Fin n) ℝ (V d))
    (ha : selfAdj A) (hu : ∀ k, selfAdj (U k))
    (h : ∀ i, Tendsto (fun k => quad (U k) (probe b i)) l (𝓝 (quad A (probe b i)))) :
    Tendsto U l (𝓝 A) := by
  apply tendsto_of_basis_quad b ha hu
  · intro i
    simpa only [probe, Equiv.symm_apply_apply, Sum.elim_inl] using
      h (Fintype.equivFin (ProbeIndex n) (.inl i))
  · intro i j
    simpa only [probe, Equiv.symm_apply_apply, Sum.elim_inr] using
      h (Fintype.equivFin (ProbeIndex n) (.inr (i,j)))

theorem pd_invertible (h : pd A) : A.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := A.inverse)
  · exact ContinuousLinearMap.ext (apply_inverse h)
  · exact ContinuousLinearMap.ext (inverse_apply h)

theorem inverse_continuousAt (h : pd A) :
    ContinuousAt (fun B : Tensor d => B.inverse) A :=
  ((pd_invertible h).contDiffAt_map_inverse (n := 0)).continuousAt

theorem tendsto_inverse (h : pd A) (hu : Tendsto U l (𝓝 A)) :
    Tendsto (fun k => (U k).inverse) l (𝓝 A.inverse) :=
  (inverse_continuousAt h).tendsto.comp hu

theorem eventually_pd_of_psd (h : pd A) (hu : Tendsto U l (𝓝 A))
    (hp : ∀ k, psd (U k)) : ∀ᶠ k in l, pd (U k) := by
  filter_upwards [hu.eventually (pd_invertible h).eventually_nhds] with k hk
  refine ⟨(hp k).1, fun x hx => ((hp k).2 x).lt_of_ne ?_⟩
  intro hzero
  exact hx (hk.injective (((quad_eq_zero_iff (hp k) x).mp hzero.symm).trans
    (map_zero (U k)).symm))


theorem abs_quad_le_norm (A : Tensor d) (x : V d) : |quad A x| ≤ ‖A‖ * ‖x‖^2 := by
  calc
    |quad A x| ≤ ‖x‖ * ‖A x‖ := abs_real_inner_le_norm x (A x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem root_quad {R : Tensor d} (hR : root A R) (x : V d) :
    quad A x = ‖R x‖^2 := by
  rw [quad, ← hR.2 x, hR.1.1 x (R x), real_inner_self_eq_norm_sq]

theorem pd_coercive (hA : pd A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ * ‖x‖^2 ≤ quad A x := by
  obtain ⟨R,hR⟩ := root_exists hA
  let K := ‖R.inverse‖ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg R.inverse) zero_lt_one
  have hK₂ : 0 < K^2 := pow_pos hK 2
  refine ⟨(K^2)⁻¹, inv_pos.mpr hK₂, fun x => ?_⟩
  have hx : ‖x‖ ≤ K * ‖R x‖ := by
    calc
      ‖x‖ = ‖R.inverse (R x)‖ := by rw [inverse_apply hR.1]
      _ ≤ ‖R.inverse‖ * ‖R x‖ := R.inverse.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  rw [root_quad hR, inv_mul_le_iff₀ hK₂, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

theorem eventually_pd (h : pd A) (hu : Tendsto U l (𝓝 A))
    (hs : ∀ k, selfAdj (U k)) : ∀ᶠ k in l, pd (U k) := by
  obtain ⟨δ,hδ,hlo⟩ := pd_coercive h
  have hd := (Metric.tendsto_nhds (α := Tensor d) (u := U) (a := A)).mp hu δ hδ
  filter_upwards [hd] with k hk
  have hk' : ‖A - U k‖ < δ := by
    have hd' : dist A (U k) = ‖A - U k‖ := dist_eq_norm A (U k)
    rw [← hd', dist_comm]
    exact hk
  refine ⟨hs k, fun x hx => ?_⟩
  have hp := pow_pos (norm_pos_iff.mpr hx) 2
  have hl := (le_abs_self (quad (A - U k) x)).trans (abs_quad_le_norm _ _)
  have hu' := (hl.trans_lt (mul_lt_mul_of_pos_right hk' hp)).trans_le (hlo x)
  rw [quad_sub] at hu'
  linarith

end Milton.P8
