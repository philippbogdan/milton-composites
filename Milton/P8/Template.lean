import Milton.P8.Perturb
import Milton.P8.Inserts
import Milton.P8.CubicalFacts

/-! A compact insert at each signed coordinate. The very same insert
is tested with every load and its complementary mean. The combined
readings include the volume so they are affine in the patch shares. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic MeasureTheory Set
variable {d n : ℕ} {p : Phase} {D A : Tensor d} {f t δ : ℝ} {b : Fin n → V d}

/-- Source of compact inserts at a fixed interior target. -/
def Source (p : Phase) (D : Tensor d) : Prop :=
  ∀ (f : ℝ) (A : Tensor d), 0 < f → f < 1 → pd A → strictBound p D f A →
    ∀ (r : ℕ) (F H : Fin r → V d) (ε : ℝ), 0 < ε →
      ∃ U, Cubical U ∧ Insert p D f F H (fun i => quad A (F i))
        (fun i => quad A.inverse (H i)) ε U

def shift (t : ℝ) (j : Gauge n) (a : Bool) (i : Gauge n) :=
  t * (if i = j then sign a else 0)

def complementAt (b : Fin n → V d) (f : ℝ) (A : Tensor d) (i : Gauge n) : ℝ :=
  quad A (load b i) - volumeWeight i * f

structure Template (p : Phase) (D : Tensor d) (b : Fin n → V d)
    (f : ℝ) (A : Tensor d) (t δ : ℝ) (j : Gauge n) (a : Bool) (U : Set (X d)) : Prop where
  cubic : Cubical U
  upper : ∀ i, ∃ z, localTest p (load b i) z ∧
    volumeWeight i * cubeFrac U + cubeCost U D z ≤
      measureAt b f A i + shift t j a i + 2 * (t * δ)
  lower : ∀ i, ∃ y, localTest p.other (A (load b i)) y ∧
    (∀ᵐ x ∂volume, x ∈ U → y x = 0) ∧
    cubeCost U D.inverse y - volumeWeight i * cubeFrac U ≤
      complementAt b f A i - shift t j a i + 3 * (t * δ)

theorem weight_nonneg (i : Gauge n) : 0 ≤ volumeWeight i := by
  cases i <;> simp [volumeWeight]

theorem weight_le (i : Gauge n) : volumeWeight i ≤ 1 := by
  cases i <;> simp [volumeWeight]

private theorem shift_eq (hb : Orthonormal ℝ b) (i j : Gauge n) (a : Bool) (t : ℝ) :
    shift t j a i =
      volumeWeight i * (t * (sign a * volumeWeight j)) +
        t * quad (sign a • perturb b j) (load b i) := by
  rw [quad_smul]
  have h := congrArg (fun u => t * sign a * u) (perturb_read hb i j)
  unfold shift
  split_ifs at * <;> linarith only [h]

/-- It suffices to supply one cubical insert for each test list at the
shifted point. This version also applies at a limiting fraction of one. -/
theorem template_of_insert (hb : Orthonormal ℝ b) (ht : 0 < t) (hδ : 0 < δ)
    (j : Gauge n) (a : Bool)
    (hs : ∀ (r : ℕ) (F H : Fin r → V d), ∃ U, Cubical U ∧
      Insert p D (f + t * (sign a * volumeWeight j)) F H
        (fun i => quad (A + t • sign a • perturb b j) (F i))
        (fun i => quad (A + t • sign a • perturb b j).inverse (H i)) (t*δ) U)
    (hd : ∀ i, quad (A + t • sign a • perturb b j).inverse (A (load b i)) ≤
      quad A (load b i) - t * quad (sign a • perturb b j) (load b i) + t * δ) :
    ∃ U, Template p D b f A t δ j a U := by
  let e := Fintype.equivFin (Gauge n)
  let F := load b ∘ e.symm
  let H := A ∘ F
  have hε := mul_pos ht hδ
  obtain ⟨U,hu,hU⟩ := hs _ F H
  have hfrac (i : Gauge n) := mul_le_mul_of_nonneg_left hU.fraction (weight_nonneg i)
  have hbnd (i : Gauge n) :
      |volumeWeight i * cubeFrac U -
        volumeWeight i * (f + t * (sign a * volumeWeight j))| ≤ t * δ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg i)]
    exact (hfrac i).trans (mul_le_of_le_one_left hε.le (weight_le i))
  refine ⟨U,hu,?_,?_⟩
  · intro i
    have h := hU.upper (e i)
    simp only [F,Function.comp_apply,Equiv.symm_apply_apply] at h
    obtain ⟨z,hz,he⟩ := h
    refine ⟨z,hz,?_⟩
    rw [quad_add,quad_smul] at he
    rw [measureAt,shift_eq hb]
    linarith only [he,(abs_le.mp (hbnd i)).2]
  · intro i
    have h := hU.lower (e i)
    simp only [H,F,Function.comp_apply,Equiv.symm_apply_apply] at h
    obtain ⟨y,hy,hs',he⟩ := h
    refine ⟨y,hy,hs',?_⟩
    rw [complementAt,shift_eq hb]
    linarith only [he,hd i,(abs_le.mp (hbnd i)).1]

theorem template_of_nearby (hs : Source p D) (hb : Orthonormal ℝ b)
    (ht : 0 < t) (hδ : 0 < δ) (j : Gauge n) (a : Bool)
    (hn : Nearby p D f A (sign a * volumeWeight j) (sign a • perturb b j) (load b) t δ) :
    ∃ U, Template p D b f A t δ j a U :=
  template_of_insert hb ht hδ j a
    (fun _ F H => hs _ _ hn.frac_pos hn.frac_lt hn.positive hn.bound _ F H _
      (mul_pos ht hδ)) hn.dual

theorem templates_exist (hs : Source p D) (hb : Orthonormal ℝ b)
    (ha : pd A) (hat : strictBound p D f A) (hf : 0 < f) (hf1 : f < 1) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∃ U : Gauge n → Bool → Set (X d),
      ∀ j a, Template p D b f A t δ j a (U j a) := by
  obtain ⟨t,ht,hn⟩ := nearby_exists ha hat hf hf1 volumeWeight (perturb b)
    (adj_perturb b) (load b) hδ
  choose U hU using fun j a => template_of_nearby hs hb ht hδ j a (hn j a)
  exact ⟨t,ht,U,hU⟩

end Milton.P8.Tune
