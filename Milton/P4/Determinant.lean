import Milton.P4.Order

/-!
# Linear part of the determinant at a diagonal rank-two matrix
-/

noncomputable section
namespace Milton.P4.Patch

def anchor (t : ℝ) : Mat := Matrix.diagonal ![0,t,t]

def AtAnchor (A : MatrixPoly) (t : ℝ) := AgreeMat 1 A (fun _ _ => anchor t)

def higher (M : Mat) (t : ℝ) : ℝ :=
  M.det + t*((M 0 0 * M 1 1 + M 0 0 * M 2 2) - (M 0 1 * M 1 0 + M 0 2 * M 2 0))

theorem det_expansion (M : Mat) (t : ℝ) :
    M.det = t^2 * M 0 0 + higher (M - anchor t) t := by
  simp [higher,anchor,Matrix.det_fin_three]
  ring

variable {n : ℕ} {A B : MatrixPoly} {t : ℝ}

theorem AgreeMat.higher_order (h : AgreeMat n A B) (hn : 1 ≤ n)
    (hb : ∀ i j, Vanish 1 (fun δ z => B δ z i j)) (t : ℝ) :
    Agree (n+1) (fun δ z => higher (A δ z) t) (fun δ z => higher (B δ z) t) := by
  have hm (i j k l : Fin 3) := (h i j).mul_of_order (h k l) (hb i j) (hb k l)
    hn (r := n+1) le_rfl le_rfl
  have ht' (i j k l p q : Fin 3) := (hm i j k l).mul_of_order (h p q)
    (((hb i j).mul (hb k l)).lower (show 1 ≤ 1+1 by decide)) (hb p q) (by omega)
    (r := n+1) (by omega) le_rfl
  unfold higher
  apply Agree.add
  · simp only [Matrix.det_fin_three]
    repeat' first | exact ht' _ _ _ _ _ _ | apply Agree.add | apply Agree.neg
  · exact (Agree.const t _).mul (((hm _ _ _ _).add (hm _ _ _ _)).sub
      ((hm _ _ _ _).add (hm _ _ _ _)))

theorem AgreeMat.det_linear (h : AgreeMat n A B) (hn : 1 ≤ n) (hb : AtAnchor B t) :
    Vanish (n+1) (fun δ z => (A δ z).det - (B δ z).det -
      t^2 * (A δ z 0 0 - B δ z 0 0)) := by
  have h₀ : AgreeMat n (fun _ _ => anchor t) (fun _ _ => anchor t) :=
    fun _ _ => Agree.const _ _
  have he := ((h.sub h₀).higher_order hn (fun i j => (hb i j).error) t).error
  convert he using 1
  funext δ z
  rw [det_expansion (A δ z) t,det_expansion (B δ z) t]
  ring

end Milton.P4.Patch
