import Milton.P8.RigidAssembly
import Milton.P8.RigidTraces

/-!
One common motion at each hub, determined by the locally rigid
displacement. Successive step readings telescope over one full period.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped Classical

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {x q r : X d} {u : X d → X d} {H : V d}

def assigned (L : Lattice d) (u : X d → X d) (x : X d) : Motion d :=
  if h : ∃ m, Near L u x m then Classical.choose h else Motion.stationary d

theorem Near.assigned_eq {m : Motion d} (h : Near L u x m) : assigned L u x = m := by
  have he : ∃ m, Near L u x m := ⟨_,h⟩
  rw [assigned,dite_eq_left he]
  exact Near.unique (Classical.choose_spec he) h

theorem Near.assigned {m : Motion d} (h : Near L u x m) : Near L u x (assigned L u x) :=
  h.assigned_eq.symm ▸ h

theorem read_block (M : ℕ → Motion d)
    (h : ∀ j < N, Reads L q r (M j) (M (j+1))) :
    dotProduct (L r) ((M N).base - (M 0).base) =
      (N : ℝ) * dotProduct (L r) ((M 0).rot (L q)) := by
  have hp (j : ℕ) (hj : j ≤ N) :
      dotProduct (L r) ((M j).base - (M 0).base) =
        (j : ℝ) * dotProduct (L r) ((M 0).rot (L q)) ∧
      dotProduct (L r) ((M j).rot (L q)) = dotProduct (L r) ((M 0).rot (L q)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨he,hr⟩ := ih (by omega)
      obtain ⟨he',hr'⟩ := h j hj
      refine ⟨?_,hr'.trans hr⟩
      rw [← sub_add_sub_cancel _ (M j).base,dotProduct_add,he',hr,he,Nat.cast_succ]
      ring
  exact (hp N le_rfl).1

theorem read_period (hN : 0 < (N : ℝ))
    (hm : ∀ j < N, ∃ m n, Near L u (x + (j:ℝ) • q) m ∧
      Near L u (x + ((j+1:ℕ):ℝ) • q) n ∧ Reads L q r m n)
    (hr : ∀ y, u (y + (N:ℝ) • q) = u y + (N:ℝ) • stretch H (L q)) :
    dotProduct (L r) (stretch H (L q) - (assigned L u x).rot (L q)) = 0 := by
  let M (j : ℕ) := assigned L u (x + (j:ℝ) • q)
  have h₀ : M 0 = assigned L u x := by simp [M]
  have hstep (j : ℕ) (hj : j < N) : Reads L q r (M j) (M (j+1)) := by
    obtain ⟨m,n,hm,hn,h⟩ := hm j hj
    rwa [show M j = m from hm.assigned_eq,show M (j+1) = n from hn.assigned_eq]
  obtain ⟨m,-,hm,-⟩ := hm 0 (by exact_mod_cast hN)
  simp only [Nat.cast_zero,zero_smul,add_zero] at hm
  have hn := hm.assigned.repeat hr
  have he := read_block M hstep
  rw [h₀,show M N = _ from hn.assigned_eq] at he
  simp only [add_sub_cancel_left,dotProduct_smul,smul_eq_mul] at he
  rw [dotProduct_sub,mul_left_cancel₀ hN.ne' he,sub_self]

def AlongPeriods (N : ℕ) (L : Lattice d) (H : V d) (u : X d → X d) : Prop :=
  ∀ (z : Fin d → ℤ) (x : X d),
    u (x + periodVec N z) = u x + stretch H (L (periodVec N z))

theorem AlongPeriods.step_shift (h : AlongPeriods N L H u) (i : Dir d) (x : X d) :
    u (x + (N:ℝ) • step i) = u x + (N:ℝ) • stretch H (L (step i)) := by
  have he : ∃ z : Fin d → ℤ, periodVec N z = (N:ℝ) • step i := by
    cases i with
    | none => exact ⟨fun _ => 1,by simp [periodVec,step]⟩
    | some i =>
      refine ⟨Pi.single i 1,?_⟩
      ext j
      by_cases hij : j = i <;> simp [periodVec,step,hij]
  obtain ⟨z,hz⟩ := he
  simpa only [hz,map_smul,stretch_smul] using h z x

theorem Network.read_step (D : Network L E b) (hc : Coherent L (D.frame N) u)
    (e : Active E) (j : ℕ) (hj : j < N) :
    ∃ m n, Near L u (hub d e.val.1 + (j:ℝ) • step e.val.2) m ∧
      Near L u (hub d e.val.1 + ((j+1:ℕ):ℝ) • step e.val.2) n ∧
      Reads L (step e.val.2) (b e.val.1 e.val.2) m n := by
  let a := hub d e.val.1 + (j:ℝ) • step e.val.2
  have hs : D.part e ⊆ place (trivialBasis d) a ⁻¹' D.frame N := by
    intro x hx
    apply D.frame_mem.mpr
    refine ⟨e,⟨j,hj⟩,0,?_⟩
    change x + a - (a + periodVec N 0) ∈ D.part e
    rwa [periodVec_zero,add_zero,add_sub_cancel_right]
  have hl : Coherent L (D.part e) (fun x => u (x+a)) := by
    have h := hc.pull (K := L) (J := trivialBasis d) (γ := 1)
      (fun _ => (one_smul ℝ _).symm) a hs
    simp only [one_smul] at h
    exact h
  obtain ⟨m,n,hm,hn,hr⟩ := (D.rule e).force _ hl
  refine ⟨m,n,?_,?_,hr⟩
  · simpa only [zero_add] using Near.translate (a := a) (u := u) hm
  · have he : hub d e.val.1 + ((j+1:ℕ):ℝ) • step e.val.2 = step e.val.2 + a := by
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← add_assoc,add_comm]
    rw [he]
    exact Near.translate (a := a) (u := u) hn

theorem Network.force (D : Network L E b) (hN : 0 < (N:ℝ)) (hc : Coherent L (D.frame N) u)
    (hp : AlongPeriods N L H u) : ∀ h, Fits L (E h) (b h) H := by
  intro h
  refine ⟨(assigned L u (hub d h)).rot,(assigned L u (hub d h)).skew,?_⟩
  intro i hi
  exact read_period hN (D.read_step hc ⟨(h,i),hi⟩) (hp.step_shift i)

end Milton.P8.Rigid
