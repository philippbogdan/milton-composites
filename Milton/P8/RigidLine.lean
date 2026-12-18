import Milton.P8.RigidHyperplane

/-!
One planar hub realizing a line of strains. A large prescribed rotation
makes the two columns of the target velocity difference independent and
ensures three nonzero axial readings. The diagonal bar identifies the
multipliers in the two coordinate directions.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic

private def lineBars (a b c r : ℝ) : Dir 2 → X 2
  | some i => ![![r-b,a],![-c,b+r]] i
  | none => ![r-b-c,a+b+r]

private def lineEquations (a b c r x y z s : ℝ) : Prop :=
  (r-b)*x + a*(y-s) = 0 ∧
  (-c)*(y+s) + (b+r)*z = 0 ∧
  (r-b-c)*(x+(y+s)) + (a+b+r)*((y-s)+z) = 0

private theorem line_parameters (a b c : ℝ) :
    ∃ r, b-r ≠ 0 ∧ b+r ≠ 0 ∧ r-b-c ≠ 0 ∧ a*c-b^2+r^2 ≠ 0 := by
  let r := 1 + |b| + |c| + |a*c-b^2|
  have hb : |b| < r := by unfold r; linarith [abs_nonneg c,abs_nonneg (a*c-b^2)]
  have hc : b+c < r := by
    unfold r
    linarith [le_abs_self b,le_abs_self c,abs_nonneg (a*c-b^2)]
  have hd : 0 < a*c-b^2+r^2 := by
    have hr : 1 + |a*c-b^2| ≤ r := by unfold r; linarith [abs_nonneg b,abs_nonneg c]
    have hr' : r ≤ r^2 := by nlinarith [abs_nonneg (a*c-b^2)]
    linarith [neg_le_abs (a*c-b^2)]
  exact ⟨r,sub_ne_zero.mpr ((le_abs_self b).trans_lt hb).ne,
    (show 0 < b+r by linarith [neg_le_abs b]).ne',
    (show 0 < r-b-c by linarith).ne',hd.ne'⟩

private theorem line_solution {a b c r x y z s : ℝ}
    (hp : b-r ≠ 0) (hq : b+r ≠ 0) (hd : a*c-b^2+r^2 ≠ 0)
    (h : lineEquations a b c r x y z s) :
    ∃ k, x = k*a ∧ y = k*b ∧ z = k*c := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  let k := (y-s)/(b-r)
  let l := (y+s)/(b+r)
  have hk : y-s = k*(b-r) := (div_mul_cancel₀ _ hp).symm
  have hl : y+s = l*(b+r) := (div_mul_cancel₀ _ hq).symm
  have hx : x = k*a := by
    apply mul_left_cancel₀ hp
    rw [hk] at h₁
    linarith only [h₁]
  have hz : z = l*c := by
    apply mul_left_cancel₀ hq
    rw [hl] at h₂
    linarith only [h₂]
  rw [hk,hl,hx,hz] at h₃
  have he : (l-k)*(a*c-b^2+r^2) = 0 := by linarith only [h₃]
  have hlk : l = k := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
  rw [hlk] at hl hz
  exact ⟨k,hx,by linarith only [hk,hl],hz⟩

private theorem planar_columns {A : X 2 →L[ℝ] X 2} (hA : Spin A) :
    ∃ s, A (ev 0) = ![0,s] ∧ A (ev 1) = ![-s,0] := by
  have h₁ := hA (ev 0)
  have h₂ := hA (ev 1)
  have h₃ := spin_skew hA (ev 0) (ev 1)
  simp only [ev_dot] at h₁ h₂ h₃
  refine ⟨A (ev 0) 1,?_,?_⟩
  · ext i
    fin_cases i
    · exact h₁
    · rfl
  · ext i
    fin_cases i
    · exact h₃
    · exact h₂

private theorem dir_two {P : Dir 2 → Prop} :
    (∀ i ∈ Finset.univ, P i) ↔ P (some 0) ∧ P (some 1) ∧ P none := by
  constructor
  · exact fun h => ⟨h _ (Finset.mem_univ _),h _ (Finset.mem_univ _),h _ (Finset.mem_univ _)⟩
  · rintro ⟨h₁,h₂,h₃⟩ (_|i) _
    · exact h₃
    · fin_cases i
      · exact h₁
      · exact h₂

private theorem line_system (a b c r : ℝ) (H : V 2)
    {A : X 2 →L[ℝ] X 2} {s : ℝ}
    (h₁ : A (ev 0) = ![0,s]) (h₂ : A (ev 1) = ![-s,0]) :
    (∀ i ∈ Finset.univ, dotProduct (lineBars a b c r i)
      (stretch H (step i) - A (step i)) = 0) ↔
      lineEquations a b c r (H.val (0,0)) (H.val (0,1)) (H.val (1,1)) s := by
  have hc₁ : stretch H (ev 0) - A (ev 0) = ![H.val (0,0),H.val (0,1)-s] := by
    ext i
    rw [Pi.sub_apply,stretch_ev,h₁]
    fin_cases i <;> simp [H.property 1 0]
  have hc₂ : stretch H (ev 1) - A (ev 1) = ![H.val (0,1)+s,H.val (1,1)] := by
    ext i
    rw [Pi.sub_apply,stretch_ev,h₂]
    fin_cases i <;> simp
  have hc : step (none : Dir 2) = ev 0 + ev 1 := by rw [← ev_sum,Fin.sum_univ_two]
  have hadd := (stretchMap H).map_add (ev 0) (ev 1)
  change stretch H (ev 0 + ev 1) = stretch H (ev 0) + stretch H (ev 1) at hadd
  rw [dir_two, show step (some (0:Fin 2)) = ev 0 from rfl,
    show step (some (1:Fin 2)) = ev 1 from rfl, hc,hadd,map_add,add_sub_add_comm,hc₁,hc₂]
  simp only [lineBars,dotProduct,Fin.sum_univ_two,Pi.add_apply]
  rfl

theorem readings_line (E : V 2) : Readings (Submodule.span ℝ {E}) := by
  let a := E.val (0,0)
  let b := E.val (0,1)
  let c := E.val (1,1)
  obtain ⟨r,hp,hq,hd,hdet⟩ := line_parameters a b c
  let L : Lattice 2 := ContinuousLinearEquiv.refl ℝ _
  apply one_hub L Finset.univ (lineBars a b c r)
  · rw [dir_two]
    exact ⟨sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hp)), hq, hd⟩
  intro H
  constructor
  · intro hm
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
    let A := (planarSpin (k*r)).toContinuousLinearMap
    have hA : Spin A := planarSpin_skew (k*r)
    have h₁ : A (ev 0) = ![0,k*r] := by
      change planarSpin (k*r) (ev 0) = _
      simp [planarSpin,ev]
    have h₂ : A (ev 1) = ![-(k*r),0] := by
      change planarSpin (k*r) (ev 1) = _
      simp [planarSpin,ev]
    refine ⟨A,hA,?_⟩
    apply (line_system a b c r H h₁ h₂).mpr
    rw [← hk]
    change lineEquations a b c r (k*a) (k*b) (k*c) (k*r)
    unfold lineEquations
    constructor
    · ring
    · constructor <;> ring
  · rintro ⟨A,hA,h⟩
    obtain ⟨s,h₁,h₂⟩ := planar_columns hA
    obtain ⟨k,hx,hy,hz⟩ := line_solution hp hq hdet ((line_system a b c r H h₁ h₂).mp h)
    refine Submodule.mem_span_singleton.mpr ⟨k,?_⟩
    apply Subtype.ext
    ext ⟨i,j⟩
    change k * E.val (i,j) = H.val (i,j)
    fin_cases i <;> fin_cases j
    · exact hx.symm
    · exact hy.symm
    · change k * E.val (1,0) = H.val (1,0)
      rw [E.property 1 0,H.property 1 0]
      exact hy.symm
    · exact hz.symm

end Milton.P8.Rigid.Algebra
