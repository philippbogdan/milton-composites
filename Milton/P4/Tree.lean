import Milton.P4.Jumps
import Milton.P4.Power
import Mathlib.Tactic.FinCases

/-!
From stationary columns and a first-order corrector on the same
tree to the abstract sample satisfying the jump conditions.
-/
noncomputable section
namespace Milton.P4.Tree
open Matrix Milton.Transport Milton.Transport.Tree Label
open scoped Matrix.Norms.Frobenius

variable {a : T} {b t : ℝ}

theorem layer_of_fields (ha : a.Valid) (x : a.Leaf → Label b)
    {F G : Mat} (hw : Gradient a F (fun i => (x i).W)) (hd : Gradient a G (fun i => (x i).D))
    (hz : Flux a (fun i => (x i).Z)) (hj : Flux a (fun i => J t (x i))) :
    Layer t (sample a x) := by
  induction a generalizing F G with
  | leaf => trivial
  | node n θ l r il ir =>
    obtain ⟨_,hθ,hθ',hl,hr⟩ := ha
    obtain ⟨L,R,hwl,hwr,u,hu⟩ := hw.split
    obtain ⟨L',R',hdl,hdr,v,hv⟩ := hd.split
    obtain ⟨hzl,hzr⟩ := hz.split hθ hθ'
    obtain ⟨hjl,hjr⟩ := hj.split hθ hθ'
    rw [sample, Layer]
    refine ⟨hθ.le, hθ'.le, il hl _ hwl hdl hzl hjl, ir hr _ hwr hdr hzr hjr, ?_⟩
    let x₁ : l.Leaf → Label b := fun i => x (.inl i)
    let x₂ : r.Leaf → Label b := fun i => x (.inr i)
    have ew : (sample l x₁).E W - (sample r x₂).E W = vecMulVec n u := by
      rw [hwl.mean, hwr.mean, hu]
    have ed : (sample l x₁).E D - (sample r x₂).E D = vecMulVec n v := by
      rw [hdl.mean, hdr.mean, hv]
    refine ⟨hz.jump hθ hθ' u ew, hz.jump hθ hθ' v ed, hj.jump hθ hθ' u ew,
      hj.jump hθ hθ' v ed, ?_⟩
    rw [ed, area_one]

def W₀ (a : T) (i : a.Leaf) : Mat :=
  Matrix.of fun j k => a.tr (fun n => n j * n k) i

theorem W₀_symm (a : T) (i : a.Leaf) : (W₀ a i)ᵀ = W₀ a i := by
  ext j k
  simp only [W₀, transpose_apply, of_apply, mul_comm]

theorem W₀_tr (ha : a.Valid) (i : a.Leaf) : (W₀ a i).trace = a.chi i - a.frac := by
  induction a with
  | leaf lab => cases lab <;> simp [W₀, trace, Milton.Transport.Tree.tr, chi, label, frac]
  | node n θ l r il ir =>
    obtain ⟨hn,_,_,hl,hr⟩ := ha
    have he : ∑ j, n j * n j = 1 := by simpa only [sq] using hn
    simp only [W₀, trace, diag_apply, of_apply] at il ir ⊢
    cases i with
    | inl i =>
      simp only [Milton.Transport.Tree.tr, Sum.elim_inl, chi_inl, Finset.sum_add_distrib, ← Finset.mul_sum,
        il hl, he]
      ring
    | inr i =>
      simp only [Milton.Transport.Tree.tr, Sum.elim_inr, chi_inr, Finset.sum_add_distrib, ← Finset.mul_sum,
        ir hr, he]
      ring

def N (k : Fin 3) (n : Vec) : Load := rankOne n (fun _ => n k)

theorem col_W₀ (a : T) (k : Fin 3) (i : a.Leaf) :
    col (W₀ a i) k = a.corrector (N k) i := by
  funext j l
  rw [corrector_apply]
  rfl

theorem W₀_gradient (ha : a.Valid) : Gradient a 0 (W₀ a) := by
  intro k
  simp only [col_W₀]
  exact compatible_corrector ha (fun n _ => ⟨fun _ => n k, rfl⟩)

theorem col_one (k : Fin 3) : col 1 k = basisLoad k := by
  funext j i
  simp [col, basisLoad, Pi.single_apply, Matrix.one_apply]

theorem N_proj (k : Fin 3) (n : Vec) (hn : ∑ j, n j ^ 2 = 1) (u : Fin 1 → ℝ) :
    pair (N k n) (rankOne n u) = pair (col 1 k) (rankOne n u) := by
  rw [col_one]
  change (∑ j, n j * n k * (n j * u 0)) = ∑ j, (Pi.single k 1 : Vec) j * (n j * u 0)
  have hx (j : Fin 3) : n j * n k * (n j * u 0) = n j ^ 2 * (n k * u 0) := by ring
  simp only [hx, ← Finset.sum_mul, hn]
  simp [Pi.single_apply]

theorem Z₀_flux (ha : a.Valid) : Flux a (fun i => a.chi i • (1:Mat) - W₀ a i) := by
  intro k u hu
  have h := corrector_stationary ha pair (pair (col 1 k)) (N_proj k) hu
  simp only [col_sub, col_smul, col_W₀, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, avg_sub, h, map_zero, mul_zero, sub_zero, sub_self]

theorem electric (ha : a.Valid) (z : Ratio) :
    ∃ F : a.Leaf → Mat, Gradient a 1 F ∧ Flux a (fun i => k z a i • F i) := by
  choose u hg hs using fun j => solve ha (k_pos z a) (col 1 j)
  let F : a.Leaf → Mat := fun i => Matrix.of fun r j => u j i 0 r
  have he (j : Fin 3) (i : a.Leaf) : col (F i) j = u j i := by
    funext c r
    rw [show c = 0 by exact Subsingleton.elim _ _]
    rfl
  refine ⟨F, ?_, ?_⟩
  · intro j
    simp only [he]
    exact hg j
  · intro j
    simp only [col_smul, he]
    exact hs j

end Milton.P4.Tree
