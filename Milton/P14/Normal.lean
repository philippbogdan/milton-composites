import Milton.Common.Periodic.Symbol
import Milton.Common.Loads

/-!
The identity splits into a normal dyad and an orthogonal tangential part.
Their squared lengths give the sharp constants for the two signed symbols.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.P8
open scoped InnerProductSpace

variable {d : ℕ} {n : X d} {F : V d}

def normalDyad (n : X d) : V d := sym fun i j => n i * n j

@[simp] theorem normalDyad_apply (n : X d) (i j : Fin d) :
    (normalDyad n).val (i,j) = n i * n j := by
  change (n i * n j + n j * n i) / 2 = _
  ring

theorem normalDyad_jump (n : X d) : normalDyad n ∈ strainJump n := by
  refine ⟨n, ?_⟩
  intro i j
  rw [normalDyad_apply]
  ring

theorem trace_normalDyad (hn : unitNormal n) : trace (normalDyad n) = 1 := by
  simpa only [unitNormal, trace, normalDyad_apply, sq] using hn

theorem tangential_jump (hn : unitNormal n) : eye d - normalDyad n ∈ (strainJump n)ᗮ := by
  rw [mem_orthogonal_strainJump]
  intro i
  change ∑ j, ((eye d).val (i,j) - (normalDyad n).val (i,j)) * n j = 0
  simp only [sub_mul, Finset.sum_sub_distrib, eye_apply, normalDyad_apply, mul_assoc,
    ← sq, ← Finset.mul_sum, show ∑ j, n j ^ 2 = 1 from hn, mul_one]
  simp [ite_mul]

theorem dyad_inner_eq (hn : unitNormal n) (hF : F ∈ strainJump n) :
    ⟪normalDyad n,F⟫_ℝ = trace F := by
  have h := (Submodule.mem_orthogonal _ _).mp (tangential_jump hn) F hF
  rw [inner_sub_right, inner_eye, sub_eq_zero, real_inner_comm] at h
  exact h.symm

theorem normalDyad_sq (hn : unitNormal n) :
    ⟪normalDyad n, normalDyad n⟫_ℝ = 1 :=
  (dyad_inner_eq hn (normalDyad_jump n)).trans (trace_normalDyad hn)

theorem tangential_inner_eq (hF : F ∈ (strainJump n)ᗮ) :
    ⟪eye d - normalDyad n,F⟫_ℝ = trace F := by
  rw [inner_sub_left, eye_inner,
    (Submodule.mem_orthogonal _ _).mp hF _ (normalDyad_jump n), sub_zero]

theorem tangential_sq (hn : unitNormal n) :
    ⟪eye d - normalDyad n, eye d - normalDyad n⟫_ℝ = (d : ℝ) - 1 := by
  rw [tangential_inner_eq (tangential_jump hn), ← eye_inner, inner_sub_right,
    eye_inner, trace_eye, eye_inner, trace_normalDyad hn]

def traceFactor (d : ℕ) : Sign → ℝ
  | .plus => 1
  | .minus => (d : ℝ) - 1

theorem traceFactor_pos (hd : 2 ≤ d) (σ : Sign) : 0 < traceFactor d σ := by
  have h : (1 : ℝ) < d := by exact_mod_cast hd
  cases σ <;> simp [traceFactor, h]

theorem symbol_trace_sq {σ : Sign} (hn : n ≠ 0) (hF : symbol σ n F) :
    (trace F)^2 ≤ traceFactor d σ * ⟪F,F⟫_ℝ := by
  rw [← mem_symbolSpace] at hF
  cases σ with
  | plus =>
    obtain ⟨m,hm,he⟩ := normalize_jump .void hn
    change F ∈ jump .void n at hF
    rw [he] at hF
    simpa only [dyad_inner_eq hm hF, normalDyad_sq hm, sq, traceFactor] using
      real_inner_mul_inner_self_le (normalDyad m) F
  | minus =>
    obtain ⟨m,hm,he⟩ := normalize_jump .rigid hn
    change F ∈ jump .rigid n at hF
    rw [he] at hF
    change F ∈ (strainJump m)ᗮ at hF
    simpa only [tangential_inner_eq hF, tangential_sq hm, sq, traceFactor] using
      real_inner_mul_inner_self_le (eye d - normalDyad m) F

theorem frequency_ne_zero {k : Frequency d} (K : Lattice d) (hk : k ≠ 0) :
    frequency K k ≠ 0 := by
  intro h
  have hz : (fun i => (k i : ℝ)) = 0 := K.injective (h.trans (map_zero K).symm)
  apply hk
  funext i
  exact_mod_cast (show (k i : ℝ) = 0 from congrFun hz i)

end Milton.P14
