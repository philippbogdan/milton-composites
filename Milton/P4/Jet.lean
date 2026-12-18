import Milton.P4.Determinant
import Milton.P4.Coordinates

/-!
# Solving the local determinant equation to arbitrary finite order

Integrate twice in the longitudinal coordinate. All entries of
the Hessian of the correction vanish to the present order and
its longitudinal entry cancels the leading determinant error.
-/

noncomputable section
namespace Milton.P4.Patch
open Potential

def withHessian (A : MatrixPoly) (f : Poly) : MatrixPoly :=
  fun δ z => A δ z + hess (f δ) z

def modified (α : Poly) (A : MatrixPoly) : MatrixPoly :=
  fun δ z => A δ z - δ^4 • stress (α δ z) (A δ z)

variable {A B : MatrixPoly} {α f g : Poly} {t : ℝ} {n m : ℕ}

theorem AtAnchor.poly (h : AtAnchor A t) (i j : Fin 3) :
    Vanish 0 (fun δ z => A δ z i j) := (h i j).poly

theorem AtAnchor.shift (h : AtAnchor A t) (hg : Vanish (n+2) g) :
    AgreeMat n (withHessian A g) A := by
  intro i j
  refine ⟨h.poly i j,?_⟩
  simp only [withHessian, Matrix.add_apply, add_sub_cancel_left]
  exact (hg.deriv j).deriv i

theorem AtAnchor.of_agree (h : AtAnchor A t) (hb : AgreeMat n B A) (hn : 1 ≤ n) :
    AtAnchor B t :=
  fun i j => ((hb i j).lower hn).trans (h i j)

theorem AtAnchor.modified_agree (h : AtAnchor A t) (hα : Vanish 0 α) :
    AgreeMat 4 (modified α A) A := by
  have hp : AgreeMat 0 A A := fun i j => Agree.refl (h.poly i j) _
  intro i j
  refine ⟨h.poly i j,?_⟩
  convert ((Vanish.delta.pow 4).mul ((hp.stress_agree hα i j).base)).neg using 1
  funext δ z
  simp only [modified, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem AgreeMat.modified_change (h : AgreeMat n A B) (hα : Vanish 0 α) :
    AgreeMat n (modified α A) (modified α B) ∧
    ∀ i j, Vanish (n+1) (fun δ z => modified α A δ z i j - modified α B δ z i j -
      (A δ z i j - B δ z i j)) := by
  have hh : AgreeMat (n+4) (fun δ z => δ^4 • stress (α δ z) (A δ z))
      (fun δ z => δ^4 • stress (α δ z) (B δ z)) := by
    intro i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    simpa only [mul_comm] using (h.stress_agree hα i j).times (Vanish.delta.pow 4)
  refine ⟨h.sub (hh.lower (by omega)), fun i j => ?_⟩
  convert ((hh i j).error.lower (by omega : n+1 ≤ n+4)).neg using 1
  funext δ z
  simp only [modified,Matrix.sub_apply]
  ring

theorem withHessian_add (A : MatrixPoly) (hf : Vanish m f) (hg : Vanish n g) :
    withHessian A (fun δ z => f δ z + g δ z) = withHessian (withHessian A f) g := by
  ext δ z i j
  change A δ z i j + partialD i (partialD j (fun δ z => f δ z + g δ z)) δ z =
    A δ z i j + partialD i (partialD j f) δ z + partialD i (partialD j g) δ z
  rw [hf.partial_add hg, (hf.deriv j).partial_add (hg.deriv j), add_assoc]

private theorem step (h : AtAnchor A t) (ht : 0 < t) (hα : Vanish 0 α)
    (hn : 1 ≤ n) (he : Vanish n (fun δ z => (modified α A δ z).det)) :
    ∃ g : Poly, Vanish (n+2) g ∧
      Vanish (n+1) (fun δ z => (modified α (withHessian A g) δ z).det) := by
  have hv : Vanish n (fun δ z => (modified α A δ z).det * (-(t^2)⁻¹)) :=
    he.mul (Vanish.const _)
  obtain ⟨g,hg,heq⟩ := hv.primitive
  refine ⟨g,hg,?_⟩
  have h₀ := h.of_agree (h.modified_agree hα) (by decide)
  obtain ⟨h₁,h₂⟩ := (h.shift hg).modified_change hα
  have h₃ := h₁.det_linear hn h₀
  convert h₃.add ((h₂ 0 0).mul (Vanish.const (t^2))) using 1
  funext δ z
  have hx : withHessian A g δ z 0 0 - A δ z 0 0 =
      (modified α A δ z).det * (-(t^2)⁻¹) := by
    simp only [withHessian, Matrix.add_apply, add_sub_cancel_left]
    exact congrFun (congrFun heq δ) z
  rw [hx]
  field_simp
  ring

/-- The initial determinant order four makes every potential
correction of order at least six. -/
theorem approximate (h : AtAnchor A t) (ht : 0 < t) (hα : Vanish 0 α)
    (he : Vanish 4 (fun δ z => (A δ z).det)) (m : ℕ) :
    ∃ f : Poly, Vanish 6 f ∧ Vanish m (fun δ z => (modified α (withHessian A f) δ z).det) := by
  suffices hh : ∀ n : ℕ, ∃ f : Poly, Vanish 6 f ∧
      Vanish (4+n) (fun δ z => (modified α (withHessian A f) δ z).det) by
    obtain ⟨f,hf,hg⟩ := hh m
    exact ⟨f,hf,hg.lower (by omega)⟩
  intro n
  induction n with
  | zero =>
    have hh := (h.modified_agree hα).det.vanish he
    have h₀ : withHessian A (fun _ _ => 0) = A := by
      ext δ z i j
      simp [withHessian, hess]
    refine ⟨_, Vanish.zero 6,?_⟩
    rwa [h₀]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    have h₀ := h.of_agree (h.shift (n := 4) hf) (by decide)
    obtain ⟨g,hg,h₁⟩ := step h₀ ht hα (by omega) he
    refine ⟨_,hf.add (hg.lower (by omega : 6 ≤ 4+n+2)),?_⟩
    rwa [withHessian_add A hf hg]

end Milton.P4.Patch
