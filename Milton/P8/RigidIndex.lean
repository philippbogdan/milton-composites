import Milton.P8.RigidGrid
import Mathlib.Tactic.Linarith

/-!
Distinguish the offsets of the hubs from an exact equality of vertices.
The four sampled coordinates include a formal zero coordinate. For any
two step directions, two samples have the same two step coefficients
and different hub coefficients. Their difference eliminates both step
parameters and changes the period contribution by an integer multiple.
-/
noncomputable section
namespace Milton.P8.Rigid.Grid
open Milton.Elastic

variable {d k N : ℕ} {h h' : Fin k} {i i' : Dir d} {j j' : ℕ}
variable {z z' : Fin d → ℤ} {p : X d}

private def offset : Dir 3 → ℕ
  | none => 0
  | some l => 2 ^ l.val

private def active (i : Dir 3) : Dir 3 → ℕ
  | none => 0
  | some l => if i = none ∨ i = some l then 1 else 0

private theorem separating :
    ∀ i i' : Dir 3, ∃ a b : Dir 3, active i a = active i b ∧
      active i' a = active i' b ∧ offset b < offset a ∧ offset a ≤ 4 := by
  decide

private def sample {E : Type} [Zero E] (x : Fin 3 → E) : Dir 3 → E
  | none => 0
  | some l => x l

private theorem sample_start (N : ℕ) (h : Fin k) (i : Dir 3) (j : ℕ) (z : Fin 3 → ℤ)
    (a : Dir 3) :
    sample (start N h i j z) a =
      h.val * (offset a : ℝ) + j * (active i a : ℝ) + N * ((sample z a : ℤ) : ℝ) := by
  cases a with
  | none => simp [sample,offset,active]
  | some l =>
    cases i with
    | none => simp [sample,start,hub,periodVec,step,active,offset]
    | some m =>
      by_cases he : l = m
      · subst m; simp [sample,start,hub,periodVec,step,active,offset]
      · simp [sample,start,hub,periodVec,step,active,offset,he,Ne.symm he]

private theorem offset_cancel (hN : 4*k+4 ≤ N) {a b : ℕ} (hab : b < a) (ha : a ≤ 4)
    (hd : (N : ℤ) ∣ ((h.val : ℤ) - h'.val) * ((a : ℤ) - b)) : h = h' := by
  have hm : ((h.val : ℤ) - h'.val).natAbs ≤ k := by omega
  have hn : ((a : ℤ) - b).natAbs ≤ 4 := by omega
  have hx : ((h.val : ℤ) - h'.val) * ((a : ℤ) - b) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul hm hn) (by omega)
  have hz := (mul_eq_zero.mp hx).resolve_right (by omega)
  exact Fin.ext (by omega)

private theorem spatial_index (hN : 4*k+4 ≤ N) {i i' : Dir 3} {z z' : Fin 3 → ℤ}
    (he : start N h i j z = start N h' i' j' z') : h = h' := by
  obtain ⟨a,b,hi,hi',hab,ha⟩ := separating i i'
  apply offset_cancel hN hab ha
  let m := sample z' a - sample z a - (sample z' b - sample z b)
  refine ⟨m,?_⟩
  have h₁ := congrArg (fun x : X 3 => sample x a) he
  have h₂ := congrArg (fun x : X 3 => sample x b) he
  rw [sample_start,sample_start,hi,hi'] at h₁
  rw [sample_start,sample_start] at h₂
  have hm : ((h.val : ℝ) - h'.val) * ((offset a : ℝ) - offset b) = (N : ℝ) * m := by
    unfold m
    push_cast
    linarith only [h₁,h₂]
  exact_mod_cast hm

theorem vertex_index (hd : dimOK d) (hk : d = 2 → k = 1) (hN : 4*k+4 ≤ N)
    (he : start N h i j z = start N h' i' j' z') : h = h' := by
  rcases hd with rfl | rfl
  · have : k = 1 := hk rfl
    exact Fin.ext (by omega)
  · exact spatial_index hN he

theorem vertex_of_end (hp : EndsAt (start N h i j z) (step i) p) :
    ∃ m, p = start N h i m z := by
  rcases hp with hp | hp
  · exact ⟨j,hp⟩
  · refine ⟨j+1,?_⟩
    rw [hp,start,start,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

end Milton.P8.Rigid.Grid
