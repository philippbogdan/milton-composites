import Milton.Targets.P6Ideal
import Milton.P6.Safety
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
Quarter-volume example in the fixed axes of the plate. A through D
make the uniaxial response. E and six mix rotated copies without changing
the common component normal to each join. Entries are normalized by ε₂.
-/
noncomputable section
namespace Milton.P6

open Tree

theorem valid_six : valid six := by
  norm_num [valid, six, E, D, C, B, A]

theorem depth_six : depth six = 6 := by rfl

theorem fractions :
    frac A = 3/4 ∧ frac B = 1/4 ∧ frac C = 1/2 ∧
    frac D = 1/4 ∧ frac E = 1/4 ∧ frac six = 1/4 := by
  norm_num [frac, six, E, D, C, B, A]

theorem frac_six : frac six = 1/4 := fractions.2.2.2.2.2

theorem slit_add_pos_ne_zero {z : ℂ} (hz : slit z) (r : ℝ) (hr : 0 < r) :
    z + (r : ℂ) ≠ 0 := by
  intro h
  rcases hz with hpos | him
  · exact (add_pos hpos hr).ne' (by simpa using congrArg Complex.re h)
  · exact him (by simpa using congrArg Complex.im h)

theorem six_denominators (z : ℂ) (hz : slit z) :
    Safe six z ∧ z + 3 ≠ 0 ∧ z + 1 ≠ 0 ∧ 1 + (1/2 : ℂ) * (z - 1) ≠ 0 := by
  have h₁ : z + 1 ≠ 0 := by simpa using slit_add_pos_ne_zero hz 1 zero_lt_one
  refine ⟨safe six valid_six z hz, ?_, h₁, ?_⟩
  · simpa using slit_add_pos_ne_zero hz 3 (by norm_num)
  · rw [show 1 + (1/2 : ℂ) * (z - 1) = (z + 1) / 2 by ring]
    exact div_ne_zero h₁ (by norm_num)

namespace Stages

def c (z : ℂ) := (z + 3) * (3*z + 1) / (8 * (z + 1))
def d (z : ℂ) := (3*z + 1) / (z + 3)
def T (z : ℂ) := (c z + 1) / 2
def N (z : ℂ) := (3*z + 1) / (2 * (z + 1))

end Stages

open Stages

theorem stageA (z : ℂ) (hz : slit z) :
    eval A z = ![(3*z+1)/4, (3*z+1)/4, 4*z/(z+3)] := by
  have h₃ := (six_denominators z hz).2.1
  funext k
  fin_cases k <;> norm_num [A, eval, arith, harm, denom]
  · ring
  · ring
  · rw [show 3 / 4 + (1 / 4) * z = (z + 3) / 4 by ring]
    field_simp

theorem stageB (z : ℂ) (hz : slit z) :
    eval B z = ![N z, (z+3)/4, 2*(z+1)/(z+3)] := by
  obtain ⟨_, h₃, h₁, _⟩ := six_denominators z hz
  funext k
  fin_cases k <;> norm_num [B, eval, stageA z hz, arith, harm, denom, N]
  · rw [show 2 / 3 * ((3 * z + 1) / 4) + (1 / 3) = (z+1)/2 by ring]
    field_simp
    ring
  · ring
  · field_simp
    ring

theorem stageC (z : ℂ) (hz : slit z) :
    eval C z = ![c z, c z, d z] := by
  obtain ⟨_, h₃, h₁, _⟩ := six_denominators z hz
  funext k
  fin_cases k <;> norm_num [C, eval, stageB z hz, stageA z hz, arith, harm, denom, c, d, N]
  · field_simp
    ring
  · rw [show 1/2 * ((3*z+1)/4) + (1/2) * ((z+3)/4) = (z+1)/2 by ring]
    field_simp
    ring
  · field_simp
    ring

theorem stageD (z : ℂ) (hz : slit z) :
    eval D z = ![T z, T z, N z] := by
  obtain ⟨_, h₃, h₁, _⟩ := six_denominators z hz
  funext k
  fin_cases k <;> norm_num [D, eval, stageC z hz, arith, harm, denom, T, d, N]
  · ring
  · ring
  · rw [show 1/2 + (1/2) * ((3*z+1)/(z+3)) = 2*(z+1)/(z+3) by field_simp; ring]
    field_simp

private theorem harmonic_self (θ : ℝ) {x : ℂ} (hx : x ≠ 0) :
    harm θ x x = x := by
  rw [harm, show denom θ x x = x by unfold denom; ring]
  exact mul_div_cancel_right₀ _ hx

theorem stageE (z : ℂ) (hz : slit z) :
    eval E z = ![(N z + 2*T z)/3, (2*N z + T z)/3, T z] := by
  have hD : valid D := valid_six.2.2.1.2.2.1
  have hn := eval_ne_zero D hD z hz 0
  rw [stageD z hz] at hn
  funext k
  fin_cases k <;> norm_num [E, eval, stageD z hz, arith, Equiv.swap_apply_def]
  · ring
  · ring
  · exact harmonic_self _ hn

theorem stageSix (z : ℂ) (hz : slit z) :
    eval six z = fun _ => (N z + 2*T z)/3 := by
  have hE : valid E := valid_six.2.2.1
  have hn := eval_ne_zero E hE z hz 0
  rw [stageE z hz] at hn
  funext k
  fin_cases k <;> norm_num [six, eval, stageE z hz, arith, Equiv.swap_apply_def]
  · exact harmonic_self _ hn
  · ring
  · ring

theorem response (z : ℂ) (hz : slit z) :
    (N z + 2*T z)/3 = (z^2 + 10*z + 5) / (8 * (z + 1)) ∧
    (z^2 + 10*z + 5) / (8 * (z + 1)) = K (1/4) (1/2) z := by
  obtain ⟨_, _, h₁, _⟩ := six_denominators z hz
  constructor
  · unfold N T c
    field_simp
    ring
  · norm_num [K]
    rw [show 1 + (1/2 : ℂ) * (z - 1) = (z + 1) / 2 by ring]
    field_simp
    ring

theorem eval_six (z : ℂ) (hz : slit z) :
    eval six z = fun _ => K (1/4) (1/2) z := by
  rw [stageSix z hz, (response z hz).1, (response z hz).2]

theorem construction : Construction :=
  ⟨valid_six, depth_six, frac_six,
   fun z hz => ⟨safe six valid_six z hz, eval_six z hz⟩⟩

end Milton.P6
