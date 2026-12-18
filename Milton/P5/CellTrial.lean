import Milton.P5.CellCost

/-!
One trial gradient and a uniform lower estimate for all competitors.
Completing the square at the first-order corrector determines the
quadratic and cubic coefficients with a fourth-order error in power.
-/
noncomputable section
namespace Milton.P5
open MeasureTheory Milton.Transport
open scoped Milton.Transport InnerProductSpace

variable {S : Set (T 2)} (hS : MeasurableSet S)

private theorem mask_square (t : ℝ) (d h : H 2) :
    ‖mark hS + mask hS (d-t • h)‖^2 =
      volume.real S + 2*⟪mark hS,d⟫_ℝ - 2*t*⟪mark hS,h⟫_ℝ +
      ‖mask hS d‖^2 - 2*t*⟪mask hS h,mask hS d⟫_ℝ + t^2*‖mask hS h‖^2 := by
  rw [← mark_sq hS]
  simp only [← real_inner_self_eq_norm_sq, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (mark hS) (mask hS d), real_inner_comm (mark hS) (mask hS h),
    real_inner_comm (mask hS h) (mask hS d), mark_mask hS]
  ring

private theorem error_bound {s t : ℝ} {v : V} (hs : 0 < s) (hs' : s < 1/2) (ht : 0 < t)
    (hv : v 0^2 + v 1^2 ≤ 2) (g : Col) (H' : H 2) :
    -4*t^4*‖H'‖^2 ≤ work s g g + t*‖mask hS (applied v g)‖^2 -
      2*t^2*⟪H',mask hS (applied v g)⟫_ℝ := by
  let u := mask hS (applied v g)
  have h₁ : ‖u‖^2 ≤ 4*work s g g :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (mask_norm hS _)).trans
      (applied_bound hs hs' hv g)
  have h₂ := sq_nonneg ‖u - (4*t^2) • H'‖
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm H' u, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at h₂
  change -4*t^4*‖H'‖^2 ≤ work s g g + t*‖u‖^2 - 2*t^2*⟪H',u⟫_ℝ
  linarith only [h₁,h₂,mul_nonneg ht.le (sq_nonneg ‖u‖)]

private theorem expansion_at {s t : ℝ} {v e : V} (hs : 0 < s) (hs' : s < 1/2)
    (he : v 0*e 0 + v 1*e 1 = 1) {g : Col} (hg : g ∈ G 2) :
    let a := signal s v
    let h := correct s v (mark hS)
    energy S (probe s t v) (fun _ => e) (fun _ => g - t • h) =
      shear s e + t*frac (cellData hS) - t^2*μ (cellData hS) a + t^3*K (cellData hS) a a +
      (work s g g + t*‖mask hS (applied v g)‖^2 -
       2*t^2*⟪mask hS (act a (mark hS)),mask hS (applied v g)⟫_ℝ) := by
  have hh := correct_mem hs hs' v (mark hS)
  dsimp only
  rw [cell_cost hS he ((G 2).sub_mem hg ((G 2).smul_mem _ hh)), work_sub, applied_sub,
    mask_square, correct_work hs hs' _ _ hg, correct_work hs hs' _ _ hh, correct_applied]
  simp only [cellData,frac,μ,K,real_inner_self_eq_norm_sq]
  ring

theorem cell_expansion {s t : ℝ} {v e : V} (hs : 0 < s) (hs' : s < 1/2) (ht : 0 < t)
    (hv : v 0^2 + v 1^2 ≤ 2) (he : v 0*e 0 + v 1*e 1 = 1) :
    |cellPower S (probe s t v) (fun _ => e) - shear s e - t*frac (cellData hS) +
      t^2*μ (cellData hS) (signal s v) - t^3*K (cellData hS) (signal s v) (signal s v)| ≤
      128*t^4 := by
  let h := correct s v (mark hS)
  let a := signal s v
  let c := K (cellData hS) a a
  let u := shear s e + t*frac (cellData hS) - t^2*μ (cellData hS) a + t^3*c
  let costs : Set ℝ := {r | ∃ g, Compatible g ∧
    r = energy S (probe s t v) (fun _ => e) g}
  have hh : h ∈ G 2 := correct_mem hs hs' v _
  have mem : u ∈ costs := by
    refine ⟨fun _ => (0 : Col) - t • h, fun _ => (G 2).sub_mem (G 2).zero_mem
      ((G 2).smul_mem _ hh), ?_⟩
    have eq := expansion_at hS (t := t) hs hs' he (G 2).zero_mem
    simpa only [h,u,c,a, work, applied, Pi.zero_apply, smul_zero, add_zero,
      inner_zero_right, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero] using eq.symm
  have lo : ∀ r ∈ costs, u-4*t^4*c ≤ r := by
    rintro _ ⟨g,hg,rfl⟩
    let D := g 0 + t • h
    have hD : D ∈ G 2 := (G 2).add_mem (hg 0) ((G 2).smul_mem _ hh)
    have heq : g = fun _ => D - t • h := by
      funext j
      rw [Subsingleton.elim j 0]
      exact (add_sub_cancel_right _ _).symm
    rw [heq, show h = correct s v (mark hS) from rfl, expansion_at hS hs hs' he hD]
    let H' := mask hS (act a (mark hS))
    have hK : c = ‖H'‖^2 := real_inner_self_eq_norm_sq _
    have hl := error_bound hS hs hs' ht hv D H'
    change u-4*t^4*c ≤ u + (work s D D + t*‖mask hS (applied v D)‖^2 -
      2*t^2*⟪H',mask hS (applied v D)⟫_ℝ)
    rw [hK]
    linarith only [hl]
  have h₁ : u-4*t^4*c ≤ cellPower S (probe s t v) (fun _ => e) := le_csInf ⟨_,mem⟩ lo
  have h₂ : cellPower S (probe s t v) (fun _ => e) ≤ u := csInf_le ⟨_,lo⟩ mem
  have h₃ : c ≤ 16 := cell_K_le hS hs hs' hv
  dsimp only [u,c,a] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (pow_nonneg ht.le 4),
    pow_nonneg ht.le 4]

def response (S : Set (T 2)) (t : Test) : ℝ := cellPower S t.1.val t.2

theorem cell_fits : Fits (cellData hS) (response S) := by
  intro s t v e hs hs' ht _ hv he
  exact cell_expansion hS hs hs' ht hv he

end Milton.P5
