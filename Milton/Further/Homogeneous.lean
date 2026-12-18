import Milton.P1.Answer

/-!
Paper A, Corollary 10. A positive perturbation of the coefficient of
the second entry of the first well absorbs its offset after translation.
The perturbation and the mean gradient are explicit. The anisotropy M
is eventually large, as in `Milton.P1.answer`.
-/

noncomputable section
namespace Milton.Homogeneous

open MeasureTheory Filter Milton.Transport Milton.Planar Milton.P1
open scoped Milton.Transport Classical

abbrev Mat := X 2 4
def h : ℝ := 1/10^34
def shift : Mat := ![![0,10^34], ![0,0], ![0,0], ![0,0]]

private def corr (i : Bool) : ℝ := if i then 0 else (-k) * h^2

/-- The new H_i are homogeneous quadratics on four columns. -/
def H (M : ℝ) (i : Bool) (F : Mat) := law M i F + corr i * (F 0 1)^2

def W (M : ℝ) := wells (H M) 0

private theorem koff : 0 ≤ -k ∧ -k ≤ 1 := by norm_num [k,a,b,t]

private theorem corr_nn (i : Bool) : 0 ≤ corr i := by
  cases i
  · exact mul_nonneg koff.1 (sq_nonneg _)
  · exact le_rfl

private def extra (i : Bool) : Mat →ₗ[ℝ] Mat where
  toFun F := ![![0, corr i * F 0 1], ![0,0], ![0,0], ![0,0]]
  map_add' F G := by
    funext j r
    fin_cases j <;> fin_cases r <;> simp [mul_add]
  map_smul' a F := by
    funext j r
    fin_cases j <;> fin_cases r <;> simp
    ring

theorem H_PD {M : ℝ} (hM : 1 ≤ M) (i : Bool) : PD (H M i) := by
  obtain ⟨⟨A,hs,he⟩,hp⟩ := law_PD hM i
  refine ⟨⟨A+extra i,?_,?_⟩,fun F hn =>
    add_pos_of_pos_of_nonneg (hp F hn) (mul_nonneg (corr_nn i) (sq_nonneg _))⟩
  · intro F G
    have ht := hs F G
    simp [dot,Fin.sum_univ_four,Fin.sum_univ_two,extra] at ht ⊢
    linarith
  · intro F
    rw [H,he]
    simp [dot,Fin.sum_univ_four,Fin.sum_univ_two,extra]
    ring

private def lin (M : ℝ) (F : Mat) : ℝ := M*10^68 + (2*M*10^34)*F 0 1

private theorem shifted (M : ℝ) (F : Mat) :
    W M (F+shift) = lin M F + min (law M false F + (-k)*(1+h*F 0 1)^2) (law M true F) := by
  rw [W,wells,add_zero,← min_add_add_left]
  congr 1 <;> simp [H,law,corr,phase,dual,fst,snd,lin,shift,h] <;> ring

private theorem q0 {M : ℝ} (hM : 1 ≤ M) (F : Mat) :
    (F 0 1)^2 ≤ law M false F := by
  have hd := dual_nonneg hM false (snd F)
  have hx := mul_le_mul_of_nonneg_right hM (sq_nonneg (F 0 1))
  have hy := mul_nonneg (zero_le_one.trans hM) (sq_nonneg (F 1 0))
  simp only [law]
  have h₀ : phase M false (fst F) =
      (F 0 0)^2 + M*(F 0 1)^2 + M*(F 1 0)^2 + (F 1 1)^2 := by simp [phase,fst]
  rw [h₀]
  linarith only [hd,hx,hy,sq_nonneg (F 0 0),sq_nonneg (F 1 1)]

private theorem error_bound {x c q : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (hq : x^2 ≤ q) :
    (1-2*h)*(q+c) ≤ q+c*(1+h*x)^2 ∧ q+c*(1+h*x)^2 ≤ (1+2*h)*(q+c) := by
  have h₂ : 0 ≤ q := (sq_nonneg _).trans hq
  have h₃ : c*x^2 ≤ q := (mul_le_of_le_one_left (sq_nonneg _) h₁).trans hq
  have h₄ := mul_nonneg h₀ (sq_nonneg (x+1))
  have h₅ := mul_nonneg h₀ (sq_nonneg (x-1))
  have h₆ := mul_nonneg h₀ (sq_nonneg x)
  unfold h
  constructor <;> linarith only [h₀,h₂,h₃,h₄,h₅,h₆]

private theorem estimates {M : ℝ} (hM : 1 ≤ M) (F : Mat) :
    lin M F + (1-2*h)*(wells (law M) k F - k) ≤ W M (F+shift) ∧
    W M (F+shift) ≤ lin M F + (1+2*h)*(wells (law M) k F - k) := by
  have hl : 0 ≤ 1-2*h := by norm_num [h]
  have hu : 0 ≤ 1+2*h := by norm_num [h]
  have herr := error_bound koff.1 koff.2 (q0 hM F)
  have hn : 0 ≤ 2*h*law M true F := mul_nonneg (by norm_num [h]) (law_nonneg hM true F)
  have he : wells (law M) k F - k = min (law M false F + -k) (law M true F) := by
    rw [wells,← min_sub_sub_right,add_sub_cancel_right,sub_eq_add_neg]
  rw [shifted,he,mul_min_of_nonneg _ _ hl,mul_min_of_nonneg _ _ hu]
  exact ⟨add_le_add le_rfl (min_le_min herr.1 (by linarith only [hn])),
    add_le_add le_rfl (min_le_min herr.2 (by linarith only [hn]))⟩

private def minor (M : ℝ) (F : Mat) : ℝ :=
  lin M (F-shift) + (1-2*h)*(layerInf (assigned M) (F-shift) - k)

private theorem minor_le {M : ℝ} (hM : 1 ≤ M) (F : Mat) :
    minor M F ≤ W M F := by
  have hx := (estimates hM (F-shift)).1
  rw [sub_add_cancel] at hx
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (layerInf_minorant hM _) _) (by norm_num [h]))) hx

private theorem minor_rank {M : ℝ} (hM : 1 ≤ M) : RankOneConvex (minor M) := by
  rintro F G ⟨n,a,he⟩ θ hθ hθ'
  have hfg : (F-shift)-(G-shift) = rankOne n a := by
    rw [sub_sub_sub_cancel_right,he]
  have he' : (θ • F+(1-θ) • G)-shift = θ • (F-shift)+(1-θ) • (G-shift) := by
    funext j i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have hl := layerInf_convex hM (F-shift) (G-shift) ⟨n,a,hfg⟩ θ hθ hθ'
  have hlin : lin M (θ • (F-shift)+(1-θ) • (G-shift)) =
      θ*lin M (F-shift) + (1-θ)*lin M (G-shift) := by
    simp only [lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold minor
  rw [he',hlin]
  linarith only [mul_le_mul_of_nonneg_left hl (by norm_num [h] : 0 ≤ 1-2*h)]

private def base : ℝ := 2*omega v rotated + c₀

private theorem rank_est {M : ℝ} (hM : 1 ≤ M) :
    lin M mean + (1-2*h)*(base + 5/10^7*t^3 - k) ≤ RW (W M) (mean+shift) := by
  have hb : base + 5/10^7*t^3 ≤ layerInf (assigned M) mean := by
    refine le_csInf (costs_nonempty _ _) ?_
    rintro _ ⟨T,g,hT,hg,rfl⟩
    rw [base,add_assoc]
    exact (add_le_add le_rfl (P2.tree_gap M hM T hT)).trans (tree_assigned hM hT hg)
  refine le_csSup_of_le ?_ ⟨minor M,minor_rank hM,minor_le hM,rfl⟩ ?_
  · refine ⟨W M (mean+shift),?_⟩
    rintro _ ⟨V,_,hv,rfl⟩
    exact hv _
  · rw [minor,add_sub_cancel_right]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hb _) (by norm_num [h]))

private theorem int_W (M : ℝ) {V : T 2 → Mat} (hv : L2Entries V) :
    Integrable (fun x => W M (V x)) := by
  have hi (i : Bool) : Integrable (fun x => H M i (V x)) :=
    (int_law M i hv).add ((int_sq (hv 0 1)).const_mul _)
  exact (hi false).inf ((hi true).add (integrable_const 0))

set_option maxRecDepth 4000 in
private theorem Q_trial {M : ℝ} (hM : 1 ≤ M) {g : Field 2 4} (hg : Compatible g) :
    QW (W M) (mean+shift) ≤
      lin M mean + (1+2*h)*(meanEnergy (wells (law M) k) mean g - k) := by
  have hb : QW (W M) (mean+shift) ≤ meanEnergy (W M) (mean+shift) g := by
    refine csInf_le ?_ ⟨g,hg,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨w,_,rfl⟩
    have hn (i : Bool) (F : Mat) : 0 ≤ H M i F :=
      add_nonneg (law_nonneg hM i _) (mul_nonneg (corr_nn i) (sq_nonneg _))
    exact integral_nonneg (fun x => le_min (hn false _) (add_nonneg (hn true _) le_rfl))
  have hx := ((Lp.memLp (g 0 1)).integrable (by norm_num)).const_mul (2*M*10^34)
  have hl : Integrable (fun x => lin M mean + (2*M*10^34) * g 0 1 x) :=
    (integrable_const (μ := (volume : Measure (T 2))) (lin M mean)).add hx
  have hz : (∫ x, lin M mean + (2*M*10^34) * g 0 1 x) = lin M mean := by
    rw [integral_add (integrable_const (lin M mean)) hx,integral_const_mul,gradient_integral (hg 0)]
    simp
  have hw := int_wells M (total_L2 mean g)
  have hp : Integrable (fun x => (1+2*h)*(wells (law M) k (total mean g x) - k)) :=
    (hw.sub (integrable_const k)).const_mul (1+2*h)
  have hval : (∫ x, (1+2*h)*(wells (law M) k (total mean g x) - k)) =
      (1+2*h)*(meanEnergy (wells (law M) k) mean g - k) := by
    rw [integral_const_mul,integral_sub hw (integrable_const k)]
    simp only [integral_const,probReal_univ,one_smul]
    rfl
  refine hb.trans ?_
  rw [← hval,← hz,← integral_add hl hp]
  apply integral_mono (int_W M (total_L2 (mean+shift) g)) (hl.add hp)
  intro x
  have he : total (mean+shift) g x = total mean g x + shift := by
    funext j i
    simp only [total,Pi.add_apply]
    ring
  have hi : lin M (total mean g x) = lin M mean + 2*M*10^34*g 0 1 x := by
    simp only [lin,total]
    ring
  have hut := (estimates hM (total mean g x)).2
  rw [← he,hi] at hut
  exact hut

/-- For every sufficiently large M, both homogeneous quadratics are positive
definite and their minimum has a strict, quantitatively bounded gap. -/
theorem homogeneous_gap :
    ∀ᶠ M : ℝ in atTop, (∀ i, PD (H M i)) ∧
      QW (W M) (mean+shift) + 3/10^31 < RW (W M) (mean+shift) := by
  filter_upwards [paired_bounds] with M hpair
  obtain ⟨hM,hq,_⟩ := hpair
  have hz : Compatible (0 : Field 2 4) := fun _ => (G 2).zero_mem
  unfold QW at hq
  obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (s := {r : ℝ | ∃ g, Compatible g ∧ r = meanEnergy (wells (law M) k) mean g})
    ⟨_,0,hz,rfl⟩ hq
  have hh : (1+2*h)*(base + 1/10^7*t^3 - k) + 3/10^31 <
      (1-2*h)*(base + 5/10^7*t^3 - k) := by
    norm_num [base,omega,v,rotated,k,c₀,a,b,active,t,h,f₀]
  refine ⟨H_PD hM,lt_of_lt_of_le ?_ (rank_est hM)⟩
  have he' : meanEnergy (wells (law M) k) mean g < base + 1/10^7*t^3 := by
    rw [base,add_assoc]
    exact he
  linarith only [Q_trial hM hg,hh,
    mul_le_mul_of_nonneg_left he'.le (by norm_num [h] : 0 ≤ 1+2*h)]

end Milton.Homogeneous
