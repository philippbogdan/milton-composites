import Milton.P9.BlockBoxes
import Milton.Common.ChordScale

/-!
A prescribed pressure and the ideal product pressure on a given tile
have identical mass and first moments. Correct their difference by a
compact symmetric stress on a translate of the same convex body.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {w B B' : ℝ} {i : Fin d} {k : FaceTile M i}
variable {s : Bool} {p q : X d → ℝ}

def changeLoad (v : X d) (p q : X d → ℝ) (x : X d) : X d := (p x-q x) • v

theorem change_smooth (hp : Pressure w B s i k p) (hq : Pressure w B' s i k q)
    (v : X d) : ContDiff ℝ ∞ (changeLoad v p q) :=
  (hp.smooth.sub hq.smooth).smul contDiff_const

theorem change_support (hp : Pressure w B s i k p) (hq : Pressure w B' s i k q)
    (v : X d) : tsupport (changeLoad v p q) ⊆ spot w s i k := by
  apply closure_minimal _ (spot_closed _ _ _ _)
  intro x hx
  by_contra hn
  have h₁ : p x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hp.inside h))
  have h₂ : q x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hq.inside h))
  exact hx (by simp [changeLoad,h₁,h₂])

theorem change_bound (hp : Pressure w B s i k p) (hq : Pressure w B' s i k q)
    (v x : X d) : ‖changeLoad v p q x‖ ≤ (B+B') * ‖v‖ := by
  rw [changeLoad,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (hp.bound x) (hq.bound x))) (norm_nonneg _)

theorem change_force (h : Size M w) (hp : Pressure w B s i k p) (hq : Pressure w B' s i k q)
    (v : X d) : (∫ x, changeLoad v p q x) = 0 := by
  unfold changeLoad
  rw [integral_smul_const,integral_sub
    (hp.smooth.continuous.integrable_of_hasCompactSupport (hp.compact h))
    (hq.smooth.continuous.integrable_of_hasCompactSupport (hq.compact h)),
    hp.mass,hq.mass,sub_self,zero_smul]

theorem change_first (h : Size M w) (hp : Pressure w B s i k p) (hq : Pressure w B' s i k q)
    (v : X d) (j l : Fin d) : (∫ x, x j * changeLoad v p q x l) = 0 := by
  simp only [changeLoad,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_sub]
  have hi : Integrable (fun x : X d => x j * p x) :=
    ((continuous_apply j).mul hp.smooth.continuous).integrable_of_hasCompactSupport
      (hp.compact h).mul_left
  have hj : Integrable (fun x : X d => x j * q x) :=
    ((continuous_apply j).mul hq.smooth.continuous).integrable_of_hasCompactSupport
      (hq.compact h).mul_left
  rw [integral_mul_const,integral_sub hi hj,hp.first,hq.first,sub_self,zero_mul]

theorem copy_shape (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i) :
    bodyCopy (center w s i k) 1 (shape w i) = box w s i k := by
  ext x
  rw [bodyCopy_mem zero_lt_one,inv_one,one_smul]
  rfl

structure OnTile (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i)
    (f : X d → X d) (C : ℝ) (σ : Field d) : Prop where
  smooth : ContDiff ℝ ∞ σ
  inside : tsupport σ ⊆ box w s i k
  bound : ∀ x, ‖σ x‖ ≤ C
  div : ∀ x, divStress σ x = f x

theorem correct_tile (hw : 0 < w) (hw' : w < 1/64) (i : Fin d)
    (hb : 0 < B) (hb' : 0 < B') (v : X d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, Size M w → ∀ (s : Bool) (k : FaceTile M i)
      (p q : X d → ℝ), Pressure w B s i k p → Pressure w B' s i k q →
      ∃ σ : Field d, OnTile w s i k (changeLoad v p q) C σ := by
  obtain ⟨A,hA,ht⟩ := chord_correction_sup_scaled (shape_open w i) (shape_bounded hw' i)
    (shape_convex w i) (shape_nonempty hw i)
  refine ⟨A*((B+B')*‖v‖),by positivity,?_⟩
  intro M h s k p q hp hq
  have hu : tsupport (changeLoad v p q) ⊆ bodyCopy (center w s i k) 1 (shape w i) := by
    rw [copy_shape]
    exact (change_support hp hq v).trans (spot_box h)
  obtain ⟨σ,hσ,hs,hd,hb⟩ := ht _ _ zero_lt_one _ (by positivity) _ (change_smooth hp hq v)
    hu (change_bound hp hq v) (change_force h hp hq v)
    (fun j l => (change_first h hp hq v j l).trans (change_first h hp hq v l j).symm)
  rw [copy_shape] at hs
  exact ⟨σ,hσ,hs,fun x => by simpa only [one_mul] using hb x, fun x => funext (hd x)⟩

theorem norm_tile_sum (h : Size M w) {σ : FaceTile M i → Field d}
    (hs : ∀ k, tsupport (σ k) ⊆ box w s i k) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ k x, ‖σ k x‖ ≤ C) (x : X d) :
    ‖∑ k, σ k x‖ ≤ ((6^d:ℕ):ℝ) * C := by
  classical
  let t := Finset.univ.filter fun k => σ k x ≠ 0
  have hx (k) (hk : k ∈ t) : x ∈ box w s i k :=
    hs k (subset_tsupport _ (Finset.mem_filter.mp hk).2)
  have ht : t.card ≤ 6^d := by
    have hle := Finset.card_le_card_of_injOn (s := t) (t := Finset.univ) color
      (fun _ _ => Finset.mem_univ _)
      (fun k hk l hl he => box_color h (hx k hk) (hx l hl) he)
    simpa [Fintype.card_fun] using hle
  have he : (∑ k ∈ t, σ k x) = ∑ k, σ k x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k hk hn
    exact by_contra (fun h' => hn (Finset.mem_filter.mpr ⟨hk,h'⟩))
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hb k x).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc

end Milton.P9.Central
