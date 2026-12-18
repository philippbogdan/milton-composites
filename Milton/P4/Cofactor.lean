import Milton.P4.Hessian
import Milton.P6.Windows
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

/-!
The cofactor of a Hessian. Pairing the two gradient columns in Fourier
space avoids differentiating either a third time. At frequency k the two
frequencies paired by Parseval differ by k. Their cross product is normal
to k and vanishes when k is zero.
-/
noncomputable section
namespace Milton.P4.Potential
open Milton.P6 MeasureTheory UnitAddTorus
open scoped Milton.P6 InnerProductSpace Topology ComplexConjugate

private theorem coeff_shift (k l : Freq) (v : H) :
    ⟪mode l, modulate (-k) v⟫_ℂ = ⟪mode (l+k), v⟫_ℂ := by
  rw [coeff_int, coeff_int]
  apply integral_congr_ae
  filter_upwards [modulate_apply (-k) v] with x hx
  rw [hx, neg_add, mFourier_add, mul_assoc]

private theorem shifted_pair (k : Freq) (u v : H) :
    HasSum (fun l : Freq => conj ⟪mode l, u⟫_ℂ * ⟪mode (l + k), v⟫_ℂ)
      ⟪u, modulate (-k) v⟫_ℂ := by
  apply (mFourierBasis.hasSum_inner_mul_inner u (modulate (-k) v)).congr_fun
  intro l
  rw [← coeff_shift k l v, coe_mFourierBasis, inner_conj_symm]
  rfl

private theorem minor_pair (k : Freq) (w u v u' v' : H)
    (he : ∀ᵐ x : T, w x = conj (u x) * v x - conj (u' x) * v' x) :
    ⟪mode k, w⟫_ℂ = ⟪u, modulate (-k) v⟫_ℂ - ⟪u', modulate (-k) v'⟫_ℂ := by
  have a := L2.integrable_inner (𝕜 := ℂ) u (modulate (-k) v)
  have b := L2.integrable_inner (𝕜 := ℂ) u' (modulate (-k) v')
  rw [coeff_int, L2.inner_def, L2.inner_def, ← integral_sub a b]
  apply integral_congr_ae
  filter_upwards [he, modulate_apply (-k) v, modulate_apply (-k) v'] with x hx hy hz
  rw [hx, RCLike.inner_apply', RCLike.inner_apply', hy, hz]
  ring

private def wedge (k l : Freq) (u v : W) (i : Fin 3) : ℂ :=
  conj ⟪mode l, u (i+1)⟫_ℂ * ⟪mode (l+k), v (i+2)⟫_ℂ -
    conj ⟪mode l, u (i+2)⟫_ℂ * ⟪mode (l+k), v (i+1)⟫_ℂ

private theorem wedge_zero (l : Freq) {u v : W} (hu : u ∈ G) (hv : v ∈ G) (i : Fin 3) :
    wedge 0 l u v i = 0 := by
  obtain ⟨a,ha⟩ := gradient_symbol hu l
  obtain ⟨b,hb⟩ := gradient_symbol hv l
  simp only [wedge, add_zero, ha, hb, map_mul, map_intCast]
  ring

private theorem wedge_balance (k l : Freq) {u v : W} (hu : u ∈ G) (hv : v ∈ G) :
    (k 0 : ℂ) * wedge k l u v 0 + (k 1 : ℂ) * wedge k l u v 1 +
      (k 2 : ℂ) * wedge k l u v 2 = 0 := by
  obtain ⟨a,ha⟩ := gradient_symbol hu l
  obtain ⟨b,hb⟩ := gradient_symbol hv (l+k)
  simp only [wedge, ha, hb, map_mul, map_intCast, Pi.add_apply, Int.cast_add,
    zero_add, show (1:Fin 3)+1 = 2 by decide, show (1:Fin 3)+2 = 0 by decide,
    show (2:Fin 3)+1 = 0 by decide, show (2:Fin 3)+2 = 1 by decide]
  ring

private theorem cross_balanced {w u v : W} (hu : u ∈ G) (hv : v ∈ G)
    (he : ∀ i, ∀ᵐ x : T, (w i) x =
      conj ((u (i+1)) x) * (v (i+2)) x - conj ((u (i+2)) x) * (v (i+1)) x) :
    w ∈ Gᗮ ∧ mean w = 0 := by
  have hs (k : Freq) (i : Fin 3) : HasSum (fun l => wedge k l u v i) ⟪mode k, w i⟫_ℂ := by
    rw [minor_pair k _ _ _ _ _ (he i)]
    exact (shifted_pair k _ _).sub (shifted_pair k _ _)
  have hd (k : Freq) : ∑ i, (k i : ℂ) * ⟪mode k, w i⟫_ℂ = 0 := by
    rw [Fin.sum_univ_three]
    have h := (((hs k 0).mul_left (k 0 : ℂ)).add ((hs k 1).mul_left (k 1 : ℂ))).add
      ((hs k 2).mul_left (k 2 : ℂ))
    exact h.unique (hasSum_zero.congr_fun fun l => wedge_balance k l hu hv)
  constructor
  · unfold G
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      rw [PiLp.inner_apply]
      simpa only [WithLp.ofLp_toLp, inner_smul_left, map_intCast] using hd k
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [inner_smul_left, hb, mul_zero]
  · funext i
    rw [mean_inner, axis_inner]
    exact (hs 0 i).unique (hasSum_zero.congr_fun fun l => wedge_zero l hu hv i)

private theorem adj_entry (A : Mat) (h : A.IsSymm) (i j : Fin 3) :
    A.adjugate i j = A (i+1) (j+1) * A (i+2) (j+2) - A (i+2) (j+1) * A (i+1) (j+2) := by
  have e : A.adjugate i j = A.adjugate j i := by
    change A.adjugate i j = A.adjugate.transpose i j
    rw [Matrix.adjugate_transpose, h.eq]
  rw [e, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.reduceFinMk] <;> ring

/-- The columns of the adjugate are equilibrated on the entire torus and
have zero mean, including for Hessians with mismatched opposite faces. -/
theorem cofactor {Ψ : X → ℝ} (h : ContDiff ℝ 2 Ψ) (hm : Match Ψ) (j : Fin 3) :
    ∃ v ∈ Gᗮ, Represents (fun x => (hess Ψ (q x)).adjugate) j v ∧ mean v = 0 := by
  obtain ⟨u,hu,ru⟩ := gradient h hm (j+1)
  obtain ⟨v,hv,rv⟩ := gradient h hm (j+2)
  obtain ⟨w,rw'⟩ := continuous_rep (hess_continuous h).matrix_adjugate j
  suffices hw : w ∈ Gᗮ ∧ mean w = 0 from ⟨w,hw.1,rw',hw.2⟩
  apply cross_balanced hu hv
  intro i
  filter_upwards [rw' i, ru (i+1), rv (i+2), ru (i+2), rv (i+1)] with x hw hu₁ hv₂ hu₂ hv₁
  rw [hw,hu₁,hv₂,hu₂,hv₁, adj_entry _ (hess_symm h (q x)), Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.conj_ofReal, Complex.conj_ofReal]

end Milton.P4.Potential
