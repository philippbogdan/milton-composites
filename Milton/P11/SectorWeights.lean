import Milton.P11.JetBounds

/-!
Cut according to the three signed coordinates u, whose sum is zero.
The dominant axis is the one for which the other two signs agree.
In a transition strip the weights need only sum to one.
-/
noncomputable section
namespace Milton.P11.Interior
open Milton.Elastic Filter Set
open scoped ContDiff Topology

theorem normal_bound (i : Axis) (j : Fin 2) : |normal i j| ≤ 1 := by
  have h : Real.sqrt 3 ≤ 2 := by nlinarith [sqrt3_sq]
  fin_cases i <;> fin_cases j <;> norm_num [normal,ca,da,abs_of_pos sqrt3_pos] <;> linarith [sqrt3_pos]

theorem jet_coord (b : ℝ) (hb : 0 ≤ b) (z : X 2) (i : Axis) (hi : |u i z| ≤ b) :
    Jet b z (u i) b := by
  refine ⟨u_smooth i, hi, ?_, ?_⟩
  · intro j
    rw [u_partial, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb (normal_bound i j)
  · intro j k
    rw [show partialX k (u i) = fun _ => normal i k from funext (u_partial i k)]
    simpa only [partialX_const, mul_zero, abs_zero] using hb

private def coord (b : ℝ) (i : Axis) (z : X 2) := b⁻¹ * u i z

private theorem coord_smooth (b : ℝ) (i : Axis) : ContDiff ℝ ∞ (coord b i) :=
  contDiff_const.mul (u_smooth i)

private theorem partial_coord (b : ℝ) (i : Axis) (j : Fin 2) (z : X 2) :
    partialX j (coord b i) z = b⁻¹ * normal i j := by
  unfold coord
  rw [partialX_mul contDiff_const (u_smooth _), partialX_const, u_partial, mul_zero, add_zero]

private theorem partial_cut {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (b : ℝ)
    (i : Axis) (j : Fin 2) (z : X 2) :
    partialX j (fun x => φ (coord b i x)) z = deriv φ (coord b i z) * (b⁻¹ * normal i j) := by
  have he := ((hφ.differentiable (by simp) (coord b i z)).hasDerivAt.comp_hasFDerivAt z
    (((coord_smooth b i).differentiable (by simp) z).hasFDerivAt)).fderiv
  change fderiv ℝ (φ ∘ coord b i) z (Pi.single j 1) = _
  rw [he, ← partial_coord b i j]
  rfl

def cut (b : ℝ) (i : Axis) (z : X 2) := Real.smoothTransition (coord b i z)

theorem cut_smooth (b : ℝ) (i : Axis) : ContDiff ℝ ∞ (cut b i) :=
  Real.smoothTransition.contDiff.comp (coord_smooth b i)

private theorem step_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C ∧
      |deriv (deriv Real.smoothTransition) t| ≤ C := by
  let φ := Real.smoothTransition
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have h₁ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have h₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := ContDiff.deriv' (by simpa using h₁)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h₁.continuous.abs.add h₂.continuous.abs).continuousOn
  refine ⟨max 1 A, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have he := hA t ht
    rw [Real.norm_eq_abs] at he
    have hv := (le_abs_self _).trans (he.trans (le_max_right 1 A))
    simp only [Pi.add_apply] at hv
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hv,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hv⟩
  · have hl : ∃ c, φ =ᶠ[𝓝 t] fun _ => c := by
      by_cases h : t < 0
      · exact ⟨0, (gt_mem_nhds h).mono fun _ ht' => Real.smoothTransition.zero_of_nonpos ht'.le⟩
      · have hh : 1 < t := lt_of_not_ge fun h' => ht ⟨le_of_not_gt h,h'⟩
        exact ⟨1, (lt_mem_nhds hh).mono fun _ ht' => Real.smoothTransition.one_of_one_le ht'.le⟩
    obtain ⟨c,hc⟩ := hl
    change |deriv φ t| ≤ _ ∧ |deriv (deriv φ) t| ≤ _
    rw [hc.deriv_eq, hc.deriv.deriv_eq]
    simp [show (0:ℝ) ≤ max 1 A from zero_le_one.trans (le_max_left _ _)]

theorem cut_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ b, 0 < b → ∀ z i, Jet b z (cut b i) C := by
  obtain ⟨C,hC,h⟩ := step_bound
  have h₁ : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    ContDiff.deriv' (by simpa using (Real.smoothTransition.contDiff (n := ⊤)))
  refine ⟨C, hC, fun b hb z i => ⟨cut_smooth _ _, ?_, ?_, ?_⟩⟩
  · unfold cut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans hC
  · intro j
    unfold cut
    rw [partial_cut Real.smoothTransition.contDiff]
    set q := deriv Real.smoothTransition (coord b i z)
    rw [show b * (q * (b⁻¹ * normal i j)) = q * normal i j by field_simp,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (normal_bound i j)).trans (h _).1
  · intro j k
    rw [show partialX k (cut b i) =
        fun x => deriv Real.smoothTransition (coord b i x) * (b⁻¹ * normal i k) from
        funext (partial_cut Real.smoothTransition.contDiff b i k),
      partialX_mul (show ContDiff ℝ ∞ (fun x => deriv Real.smoothTransition (coord b i x)) from
        h₁.comp (coord_smooth _ _)) contDiff_const,
      partialX_const, mul_zero, zero_add, partial_cut h₁]
    set q := deriv (deriv Real.smoothTransition) (coord b i z)
    rw [show b * (b * (b⁻¹ * normal i k * (q * (b⁻¹ * normal i j)))) =
        q * normal i k * normal i j by field_simp,
      abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (normal_bound i j)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (normal_bound i k)).trans (h _).2)

private def agree (x y : ℝ) : ℝ := x*y + (1-x)*(1-y)

private def weights (s : Axis → ℝ) : Axis → ℝ :=
  ![1 - agree (s 0) (s 2) - agree (s 0) (s 1),
    agree (s 0) (s 2), agree (s 0) (s 1)]

def weight (b : ℝ) (i : Axis) (z : X 2) := weights (fun j => cut b j z) i

theorem weight_smooth (b : ℝ) (i : Axis) : ContDiff ℝ ∞ (weight b i) := by
  have he (j : Axis) : ContDiff ℝ ∞ (fun z => agree (cut b 0 z) (cut b j z)) :=
    ((cut_smooth _ _).mul (cut_smooth _ _)).add
      ((contDiff_const.sub (cut_smooth _ _)).mul (contDiff_const.sub (cut_smooth _ _)))
  fin_cases i
  · exact (contDiff_const.sub (he 2)).sub (he 1)
  · exact he 2
  · exact he 1

theorem weight_sum (b : ℝ) (z : X 2) : ∑ i, weight b i z = 1 := by
  simp [Fin.sum_univ_three, weight, weights]
  ring

theorem weight_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ b, 0 < b → ∀ z i, Jet b z (weight b i) C := by
  obtain ⟨K,hK,h⟩ := cut_bound
  let A := 4*K*K + 4*(1+K)*(1+K)
  have hA : 0 ≤ A := by
    unfold A
    have : 0 ≤ K := by linarith
    positivity
  refine ⟨1+A+A, by linarith, fun b hb z i => ?_⟩
  have h₁ : Jet b z (fun _ => 1) 1 := by simpa using Jet.const b z 1
  have he (j : Axis) : Jet b z (fun x => agree (cut b 0 x) (cut b j x)) A :=
    ((h b hb z 0).mul (h b hb z j)).add
      ((h₁.sub (h b hb z 0)).mul (h₁.sub (h b hb z j)))
  fin_cases i
  · exact (h₁.sub (he 2)).sub (he 1)
  · exact (he 2).mono (by linarith)
  · exact (he 1).mono (by linarith)

/-- The two other signed coordinates are opposite in sign to the dominant one,
and no larger in absolute value. -/
def Dominates (i : Axis) (z : X 2) : Prop :=
  ∀ k, k ≠ i → (u k z ≤ 0 ∧ -u k z ≤ u i z) ∨ (0 ≤ u k z ∧ u i z ≤ -u k z)

def other (i j : Axis) : Axis := -(i+j)

private theorem other_ne (i j : Axis) (hij : i ≠ j) : other i j ≠ i := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

private theorem weights_vanish (i j : Axis) (hij : i ≠ j) (s : Axis → ℝ)
    (h : (s i = 1 ∧ s (other i j) = 0) ∨ (s i = 0 ∧ s (other i j) = 1)) :
    weights s j = 0 := by
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      norm_num [other,show (-(1:Axis)) = 2 by decide, show (-(2:Axis)) = 1 by decide] at h₁ h₂ <;>
        norm_num [weights,agree,h₁,h₂]

private theorem cut_high {b : ℝ} {z : X 2} {i : Axis} (hb : 0 < b) (h : b < u i z) :
    cut b i =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(u_cont i).continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact Real.smoothTransition.one_of_one_le (by
    unfold coord
    rw [inv_mul_eq_div, le_div_iff₀ hb, one_mul]
    exact hx.le)

private theorem cut_low {b : ℝ} {z : X 2} {i : Axis} (hb : 0 < b) (h : u i z < 0) :
    cut b i =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(u_cont i).continuousAt.eventually (gt_mem_nhds h)] with x hx
  exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hb.le) hx.le)

theorem weight_zero {b : ℝ} {z : X 2} {i j : Axis} (hb : 0 < b)
    (hi : Dominates i z) (hij : i ≠ j) (h : b < |u (other i j) z|) :
    weight b j =ᶠ[𝓝 z] fun _ => 0 := by
  rcases hi _ (other_ne i j hij) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonpos h₁] at h
    filter_upwards [cut_high hb (h.trans_le h₂), cut_low hb (show u (other i j) z < 0 by linarith)]
      with x hx hy
    exact weights_vanish i j hij (fun k => cut b k x) (.inl ⟨hx,hy⟩)
  · rw [abs_of_nonneg h₁] at h
    filter_upwards [cut_low hb (show u i z < 0 by linarith), cut_high hb h]
      with x hx hy
    exact weights_vanish i j hij (fun k => cut b k x) (.inr ⟨hx,hy⟩)

end Milton.P11.Interior
