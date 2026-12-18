import Milton.P4.Stationary
import Milton.P4.Laminate

/-!
Columnwise versions of the variational constraints. The matching normal
fluxes follow by testing with the variation at one fork. This is where
we pass from the definition of compatible fields to the jump identities.
-/
noncomputable section
namespace Milton.P4.Tree
open Matrix Milton.Transport Milton.Transport.Tree

variable {a l r : T} {n : Vec} {θ : ℝ}
variable {α : Type}

def sample : (a : T) → (a.Leaf → α) → Sample α
  | .leaf _, x => .atom (x ())
  | .node _ t l r, x => .mix t (sample l (fun i => x (.inl i)))
      (sample r (fun i => x (.inr i)))

theorem E_sample (a : T) (x : a.Leaf → α) (g : α → ℝ) :
    (sample a x).E g = a.avg (fun i => g (x i)) := by
  induction a with
  | leaf => rfl
  | node n θ l r il ir => rw [sample, Sample.E_mix, avg, il, ir]

def col (A : Mat) (j : Fin 3) : Load := fun _ i => A i j

theorem col_pair (A B : Mat) (i j : Fin 3) :
    pair (col A i) (col B j) = (Aᵀ * B) i j := rfl

theorem col_add (A B : Mat) (j : Fin 3) : col (A + B) j = col A j + col B j := rfl

theorem col_sub (A B : Mat) (j : Fin 3) : col (A - B) j = col A j - col B j := rfl

theorem col_smul (A : Mat) (j : Fin 3) (c : ℝ) : col (c • A) j = c • col A j := rfl

theorem col_outer (n v : Vec) (j : Fin 3) :
    col (vecMulVec n v) j = rankOne n (fun _ => v j) := rfl

theorem E_col (a : T) (x : a.Leaf → α) (g : α → Mat) (k : Fin 3) (i : Fin 3) :
    (sample a x).E g i k = a.avg (fun j => col (g (x j)) k 0 i) := by
  rw [← (sample a x).E_apply g (fun A => A i k) (by intros; rfl) (by intros; rfl),
    E_sample]
  rfl

def Gradient (a : T) (F : Mat) (u : a.Leaf → Mat) : Prop :=
  ∀ k, a.Compatible (col F k) (fun i => col (u i) k)

def Flux (a : T) (u : a.Leaf → Mat) : Prop :=
  ∀ k, Sol a (fun i => col (u i) k)

variable {F G : Mat} {u v : a.Leaf → Mat}

theorem gradient_const (a : T) (F : Mat) : Gradient a F (fun _ => F) :=
  fun k => a.compatible_const (col F k)

theorem Gradient.add (hu : Gradient a F u) (hv : Gradient a G v) :
    Gradient a (F+G) (fun i => u i + v i) := fun k => (hu k).add (hv k)

theorem Gradient.sub (hu : Gradient a F u) (hv : Gradient a G v) :
    Gradient a (F-G) (fun i => u i - v i) := fun k => (hu k).sub (hv k)

theorem Gradient.smul (hu : Gradient a F u) (c : ℝ) :
    Gradient a (c • F) (fun i => c • u i) := fun k => (hu k).smul c

theorem Gradient.mean {x : a.Leaf → α} {g : α → Mat}
    (hu : Gradient a F (fun i => g (x i))) : (sample a x).E g = F := by
  ext i j
  rw [E_col]
  let f : Load →ₗ[ℝ] ℝ := { toFun := fun v => v 0 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (hu j).avg_linear f

theorem Gradient.split {u : (node n θ l r).Leaf → Mat} (hu : Gradient (node n θ l r) F u) :
    ∃ L R : Mat, Gradient l L (fun i => u (.inl i)) ∧
      Gradient r R (fun i => u (.inr i)) ∧ ∃ v : Vec, L-R = vecMulVec n v := by
  unfold Gradient at hu
  simp only [Compatible] at hu
  choose c hl hr using hu
  let v : Vec := fun k => c k 0
  have hv (k : Fin 3) : col (vecMulVec n v) k = rankOne n (c k) := by
    funext j i
    rw [show j = 0 by exact Subsingleton.elim _ _]
    rfl
  refine ⟨F + (1-θ) • vecMulVec n v, F - θ • vecMulVec n v, ?_, ?_, v, ?_⟩
  · intro k
    rw [col_add, col_smul, hv]
    exact hl k
  · intro k
    rw [col_sub, col_smul, hv]
    exact hr k
  · module

theorem flux_const (a : T) (F : Mat) : Flux a (fun _ => F) :=
  fun k => sol_const a (col F k)

theorem Flux.add (hu : Flux a u) (hv : Flux a v) :
    Flux a (fun i => u i + v i) := fun k => (hu k).add (hv k)

theorem Flux.sub (hu : Flux a u) (hv : Flux a v) :
    Flux a (fun i => u i - v i) := fun k => (hu k).sub (hv k)

theorem Flux.smul (hu : Flux a u) (c : ℝ) :
    Flux a (fun i => c • u i) := fun k => (hu k).smul c

variable {j : (node n θ l r).Leaf → Load}

theorem Sol.split (hs : Sol (node n θ l r) j) (hθ : 0 < θ) (hθ' : θ < 1) :
    Sol l (fun i => j (.inl i)) ∧ Sol r (fun i => j (.inr i)) := by
  have hz : rankOne n (0 : Fin 1 → ℝ) = 0 := by
    funext k i
    simp [rankOne]
  constructor
  · intro u hu
    let g : (node n θ l r).Leaf → Load := Sum.elim u (fun _ => 0)
    have hg : Compatible (node n θ l r) 0 g := by
      rw [Compatible]
      refine ⟨0, ?_⟩
      rw [hz, smul_zero, smul_zero, add_zero, sub_zero]
      exact ⟨hu, r.compatible_const _⟩
    have h := hs g hg
    simp only [avg, g, Sum.elim_inl, Sum.elim_inr, map_zero, avg_const, mul_zero,
      add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hθ.ne'
  · intro u hu
    let g : (node n θ l r).Leaf → Load := Sum.elim (fun _ => 0) u
    have hg : Compatible (node n θ l r) 0 g := by
      rw [Compatible]
      refine ⟨0, ?_⟩
      rw [hz, smul_zero, smul_zero, add_zero, sub_zero]
      exact ⟨l.compatible_const _, hu⟩
    have h := hs g hg
    simp only [avg, g, Sum.elim_inl, Sum.elim_inr, map_zero, avg_const, mul_zero,
      zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hθ').ne'

theorem Sol.normal (hs : Sol (node n θ l r) j) (hθ : 0 < θ) (hθ' : θ < 1)
    (v : Fin 1 → ℝ) :
    l.avg (fun i => pair (j (.inl i)) (rankOne n v)) =
      r.avg (fun i => pair (j (.inr i)) (rankOne n v)) := by
  let g : (node n θ l r).Leaf → Load := Sum.elim
    (fun _ => (1-θ) • rankOne n v) (fun _ => -(θ • rankOne n v))
  have hg : Compatible (node n θ l r) 0 g := by
    rw [Compatible]
    refine ⟨v, ?_⟩
    rw [zero_add, zero_sub]
    exact ⟨l.compatible_const _, r.compatible_const _⟩
  have h := hs g hg
  simp only [avg, g, Sum.elim_inl, Sum.elim_inr, ← neg_smul, map_smul, smul_eq_mul,
    avg_smul] at h
  apply (mul_left_cancel₀ (mul_pos hθ (sub_pos.mpr hθ')).ne')
  linarith

theorem mean_pair (a : T) (x : a.Leaf → α) (g : α → Mat) (j : Fin 3) (F : Load) :
    pair (col ((sample a x).E g) j) F = a.avg (fun i => pair (col (g (x i)) j) F) := by
  rw [← (sample a x).E_apply g (fun A => pair (col A j) F)
    (by intro A B; rw [col_add, map_add, LinearMap.add_apply])
    (by intro c A; rw [col_smul, map_smul, LinearMap.smul_apply]), E_sample]

theorem Flux.split {u : (node n θ l r).Leaf → Mat} (hs : Flux (node n θ l r) u)
    (hθ : 0 < θ) (hθ' : θ < 1) :
    Flux l (fun i => u (.inl i)) ∧ Flux r (fun i => u (.inr i)) :=
  ⟨fun k => ((hs k).split hθ hθ').1, fun k => ((hs k).split hθ hθ').2⟩

theorem Flux.jump {x : (node n θ l r).Leaf → α} {g A : α → Mat}
    (hs : Flux (node n θ l r) (fun i => g (x i))) (hθ : 0 < θ) (hθ' : θ < 1)
    (v : Vec) (hv : (sample l (fun i => x (.inl i))).E A -
      (sample r (fun i => x (.inr i))).E A = vecMulVec n v) :
    Sample.Jump (sample l (fun i => x (.inl i))) (sample r (fun i => x (.inr i))) A g := by
  unfold Sample.Jump
  rw [hv]
  ext i j
  rw [← col_pair, col_outer, pair_comm, col_sub, map_sub, LinearMap.sub_apply,
    mean_pair, mean_pair, Matrix.zero_apply]
  exact sub_eq_zero.mpr ((hs j).normal hθ hθ' (fun _ => v i))

end Milton.P4.Tree
