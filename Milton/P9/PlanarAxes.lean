import Milton.P9.PlanarInputs
import Milton.P9.SelectAxes
import Milton.Common.PlanarSpaces

/-! Only two classes of planar bar frames are needed. Rotate a unit
strain to a diagonal matrix, or select a single nonsingular basis
change making the generating stress satisfy the two nondegeneracy
conditions on each face. All stresses in the line use that same basis. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds Milton.P8
open scoped Matrix InnerProductSpace

theorem diagV_unit_bound {x : X 2} (h : ‖diagV x‖ = 1) (i : Fin 2) : |x i| ≤ 1 := by
  have he := real_inner_self_eq_norm_sq (diagV x)
  rw [inner_diagV,h,Fin.sum_univ_two] at he
  fin_cases i <;> rw [abs_le] <;> constructor <;>
    norm_num <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem diagonal_bars (h : PlaneDiagonal) {e : V 2} (he : ‖e‖ = 1) :
    ∃ A B : Mat 2, A*B = 1 ∧ BarsAvailable (Submodule.span ℝ {pullback A e})ᗮ := by
  obtain ⟨A,ha,x,hx⟩ := rotation_diagonal (by decide) e
  have hn : ‖diagV x‖ = 1 := by rw [← hx,ha.norm_pullback,he]
  refine ⟨A,Aᵀ,ha.self_mul_transpose,?_⟩
  rw [hx]
  exact h x (diagV_unit_bound hn) hn

theorem line_bars (h : PlaneLine) {S : V 2} (hS : S ≠ 0) :
    ∃ A B : Mat 2, A*B = 1 ∧ BarsAvailable (Submodule.span ℝ {pullback Bᵀ S}) := by
  obtain ⟨A,B,hab,hb⟩ := selectAxes (by decide) (fun _ : Unit => S) (fun _ => hS)
  refine ⟨A,B,hab,h _ fun i => ⟨(hb () i).1,?_⟩⟩
  let T := pullback Bᵀ S
  have hz : ∑ k, T.val (k,i) ≠ 0 := (hb () i).2
  change T.val (i,i) + T.val (0,1) ≠ 0
  rw [Fin.sum_univ_two] at hz
  fin_cases i
  · simpa only [Fin.zero_eta,T.property 1 0] using hz
  · rwa [add_comm] at hz

theorem span_stress_iff {d : ℕ} {A B : Mat d} (hab : A*B = 1) (S H : V d) :
    H ∈ Submodule.span ℝ {S} ↔
      pullback Bᵀ H ∈ Submodule.span ℝ {pullback Bᵀ S} := by
  rw [Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(map_smul (stressEquiv hab) a S).symm⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(stressEquiv hab).injective ?_⟩
    rw [map_smul]
    exact ha

theorem perp_stress_iff {d : ℕ} {A B : Mat d} (hab : A*B = 1) (e H : V d) :
    H ∈ (Submodule.span ℝ {e})ᗮ ↔
      pullback Bᵀ H ∈ (Submodule.span ℝ {pullback A e})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right,inner_pair hab]

theorem plane_bars (hd : PlaneDiagonal) (hl : PlaneLine)
    (R : Submodule ℝ (V 2)) (hb : R ≠ ⊥) (ht : R ≠ ⊤) :
    ∃ (A B : Mat 2) (R' : Submodule ℝ (V 2)), A*B = 1 ∧ BarsAvailable R' ∧
      ∀ H, H ∈ R ↔ pullback Bᵀ H ∈ R' := by
  rcases plane_line_or_perp R hb ht with ⟨S,rfl⟩ | ⟨e,he,rfl⟩
  · have hne : S ≠ 0 := fun h => hb (Submodule.span_singleton_eq_bot.mpr h)
    obtain ⟨A,B,hab,h⟩ := line_bars hl hne
    exact ⟨A,B,_,hab,h,span_stress_iff hab S⟩
  · let u := ‖e‖⁻¹ • e
    have hp := norm_pos_iff.mpr he
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_cancel₀ hp.ne']
    obtain ⟨A,B,hab,h⟩ := diagonal_bars hd hu
    refine ⟨A,B,_,hab,h,fun H => ?_⟩
    rw [← perp_stress_iff hab,Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [u,real_inner_smul_left,he]

end Milton.P9
