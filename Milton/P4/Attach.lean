import Milton.P4.Tree
import Milton.P4.Tests
import Milton.P4.Control

/-!
Attach the checked finite-sample inequalities to the three readings of
an arbitrary tree in the statement. All trial fields use the
same labeled tree.
-/
noncomputable section
namespace Milton.P4.Tree
open Matrix Milton.Transport Milton.Transport.Tree Label
open scoped Matrix.Norms.Frobenius

variable {a : T} {b t : ℝ}

def tags (ha : a.Valid) (hf : a.frac = 1-b) (t : ℝ) (F : a.Leaf → Mat)
    (i : a.Leaf) : Label b where
  core := a.label i
  W := W₀ a i
  D := (1+t) • (F i - 1) + b⁻¹ • W₀ a i
  symm := W₀_symm a i
  tr := by rw [W₀_tr ha, hf]; rfl

theorem tags_y (ha : a.Valid) (hf : a.frac = 1-b) (t : ℝ) (F : a.Leaf → Mat)
    (i : a.Leaf) : Y t (tags ha hf t F i) = (1+t) • F i - 1 := by
  simp only [Y, tags]
  module

theorem tags_d (ha : a.Valid) (hf : a.frac = 1-b) {F : a.Leaf → Mat}
    (hg : Gradient a 1 F) :
    Gradient a 0 (fun i => (tags ha hf t F i).D) := by
  have hx := ((hg.sub (gradient_const a 1)).smul (1+t)).add ((W₀_gradient ha).smul b⁻¹)
  rw [sub_self, smul_zero, smul_zero, add_zero] at hx
  exact hx

theorem tags_j (hb : 0 < b) (ha : a.Valid) (hf : a.frac = 1-b) (t : ℝ)
    (F : a.Leaf → Mat) (i : a.Leaf) :
    J t (tags ha hf t F i) = (b*(1+t)) • (k (high b 1 hb one_pos) a i • F i)
      - (a.chi i • (1:Mat) - W₀ a i) - (b*(1+t)) • (1:Mat) := by
  rw [J, tags_y, k_eq]
  change a.chi i • ((1+t) • F i - 1) + b • ((1+t) • (F i - 1) + b⁻¹ • W₀ a i) =
    (b*(1+t)) • ((1 + (1+1/b-1)*a.chi i) • F i) - _ - _
  rw [smul_add, smul_smul b b⁻¹, mul_inv_cancel₀ hb.ne', one_smul, smul_smul (b*(1+t))]
  have he : b*(1+t)*(1+(1+1/b-1)*a.chi i) = b*(1+t)+(1+t)*a.chi i := by
    field_simp
    ring
  rw [he]
  module

theorem tags_balanced (hb : 0 < b) (ha : a.Valid) (hf : a.frac = 1-b) (t : ℝ)
    {F : a.Leaf → Mat} (hg : Gradient a 1 F)
    (hj : Flux a (fun i => k (high b 1 hb one_pos) a i • F i)) :
    Balanced t (sample a (tags ha hf t F)) := by
  have hw : Gradient a 0 (fun i => (tags ha hf t F i).W) := W₀_gradient ha
  have hd := tags_d (t := t) ha hf hg
  refine ⟨layer_of_fields ha _ hw hd (Z₀_flux ha) ?_, hw.mean, hd.mean⟩
  simp only [tags_j hb]
  exact ((hj.smul _).sub (Z₀_flux ha)).sub (flux_const a _)

def expense (a : T) (z : Ratio) (A : a.Leaf → Mat) : ℝ :=
  a.avg (fun i => k z a i * ‖A i‖^2)

theorem avg_sum (a : T) (f : a.Leaf → Fin 3 → ℝ) :
    a.avg (fun i => ∑ j, f i j) = ∑ j, a.avg (fun i => f i j) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, avg_add]

theorem expense_cols (a : T) (z : Ratio) (A : a.Leaf → Mat) :
    expense a z A = ∑ j, a.avg (fun i => scalarPhase z.val (a.label i) (col (A i) j)) := by
  rw [← avg_sum]
  unfold expense
  congr 1
  funext i
  simp only [phase_eq, pair_same, ← Finset.mul_sum, mnorm_sq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  rfl

theorem expense_smul (a : T) (z : Ratio) (A : a.Leaf → Mat) (c : ℝ) :
    expense a z (fun i => c • A i) = c^2 * expense a z A := by
  unfold expense
  simp only [mnorm_smul, mul_left_comm _ (c^2), avg_smul]

theorem expense_eq (ha : a.Valid) (z : Ratio) (F : a.Leaf → Mat)
    (hg : Gradient a 1 F) (hj : Flux a (fun i => k z a i • F i)) :
    expense a z F = 3 * reading a z := by
  rw [expense_cols, reading, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  exact Finset.sum_congr rfl fun j _ =>
    (power_eq ha (by rw [← col_one]; exact hg j) (hj j)).symm

theorem expense_bound (ha : a.Valid) (z : Ratio) (F : a.Leaf → Mat)
    (hg : Gradient a 1 F) :
    3 * reading a z ≤ expense a z F := by
  rw [expense_cols, reading, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  apply Finset.sum_le_sum
  intro j _
  rw [← col_one]
  exact treePower_le ha (phase_nonneg z) (hg j)

theorem expense_bound_scaled (ha : a.Valid) (z : Ratio) (F : a.Leaf → Mat)
    (c : ℝ) (hc : 0 < c) (hg : Gradient a (c • (1:Mat)) F) :
    3 * c^2 * reading a z ≤ expense a z F := by
  have he := hg.smul c⁻¹
  rw [inv_smul_smul₀ hc.ne'] at he
  have hp := expense_bound ha z _ he
  rw [expense_smul] at hp
  field_simp at hp
  linarith

theorem high_eq (hb : 0 < b) (ha : a.Valid) (hf : a.frac = 1-b) (t c : ℝ)
    (hc : 0 < c) (F : a.Leaf → Mat) :
    (sample a (tags ha hf t F)).E (highEnergy t c) =
      expense a (high b c hb hc) (fun i => (1:Mat) + c • ((1+t) • F i - 1)) := by
  rw [E_sample]
  simp only [highEnergy, expense, k_eq, high, add_sub_cancel_left, tags_y]
  rfl

theorem tests (hb : 0 < b) (h1 : b < 1) (ha : a.Valid) (hf : a.frac = 1-b)
    (ht : 0 < t) :
    ∃ s : Sample (Label b), Balanced t s ∧
      dCost s ≤ (1-b) * score b t (reading a (high b 1 hb one_pos))
        (reading a (high b 2 hb (by norm_num))) ∧ weak b hb (reading a) ≤ moment s := by
  obtain ⟨F, hg, hj⟩ := electric ha (high b 1 hb one_pos)
  have hw := tags_balanced hb ha hf t hg hj
  refine ⟨_, hw, hw.score_budget hb h1 ?_ ?_, hw.weak_le_moment hb ?_⟩
  · rw [high_eq hb ha hf t 1 one_pos]
    simp only [one_smul, add_sub_cancel]
    rw [expense_smul, expense_eq ha _ _ hg hj]
    ring
  · rw [high_eq hb ha hf t 2 (by norm_num)]
    apply expense_bound_scaled ha _ _ _ (by positivity)
    have hG := (gradient_const a 1).add (((hg.smul (1+t)).sub (gradient_const a 1)).smul 2)
    rwa [show (1:Mat)+ (2:ℝ) • ((1+t) • (1:Mat) - 1) = (1+2*t) • (1:Mat) by module] at hG
  · rw [E_sample]
    have hG := (gradient_const a 1).sub ((W₀_gradient ha).smul (b^4))
    rw [smul_zero, sub_zero] at hG
    have hp := expense_bound ha (low b hb) _ hG
    simp only [expense, k_eq, low, add_sub_cancel_left] at hp
    exact hp

end Milton.P4.Tree
