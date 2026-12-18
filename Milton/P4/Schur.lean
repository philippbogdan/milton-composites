import Milton.P4.ProfileBounds

/-!
# The longitudinal Schur expression

The cubic truncation in the transverse heights eliminates the terms
of order zero and one in the logarithmic curvature defect. Small
positive terms in the transverse variables then absorb what remains.
-/

noncomputable section
namespace Milton.P4.Patch.Profile

variable {x y k : ℝ}

def defect (k x : ℝ) := (1+A k x)*A'' k x - 2*(A' k x)^2

private theorem defect_identity (k x : ℝ) :
    defect k x =
      (1+a)^2 * (v' k x)^2 *
        ((1+H (v k x))*H'' (v k x) - 2*(H' (v k x))^2)
      + (1+A k x)*((1+a)*H' (v k x)*v'' k x - d'' x)
      - d x*(1+a)*H'' (v k x)*(v' k x)^2
      + 4*(1+a)*H' (v k x)*v' k x*d' x - 2*d' x*d' x := by
  unfold defect A A' A''
  ring

private theorem H_defect {z : ℝ} (hz : |z| ≤ c*|x|) (hx : |x| ≤ 1) :
    |(1+H z)*H'' z - 2*(H' z)^2| ≤ 40*c^2*x^2 := by
  have hc := c_pos
  have hl : |z| ≤ 1 :=
    (hz.trans (mul_le_of_le_one_right hc.le hx)).trans (by linarith [c_small])
  have hb : |12+16*z+12*z^2| ≤ 40 := by
    rw [abs_le]
    constructor <;> linarith only [sq_bound hl,sq_nonneg z,abs_le.mp hl]
  have he : (1+H z)*H'' z - 2*(H' z)^2 = -(12+16*z+12*z^2)*z^2 := by
    unfold H H' H''
    ring
  rw [he,abs_mul,abs_neg,abs_pow]
  refine (mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow,sq_abs,mul_assoc]

private theorem coarse_d (hx : |x| ≤ 1) :
    |d x| ≤ 4*c*|x|^3 ∧ |d' x| ≤ 24*c*|x|^3 ∧ |d'' x| ≤ 120*c*|x|^3 := by
  have hc := c_pos
  have hl : c^2 ≤ c := by nlinarith [c_small]
  have hp {n : ℕ} (hn : 3 ≤ n) : |x|^n ≤ |x|^3 := pow_le_pow_of_le_one (abs_nonneg x) hx hn
  refine ⟨?_,(d'_bound hx).trans ?_,(d''_bound hx).trans ?_⟩
  · rw [abs_of_nonneg ((show 0 ≤ c^2*x^6 by positivity).trans (d_bounds hx).1)]
    exact (d_bounds hx).2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
      (hp (by decide)) (by positivity) (by positivity))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
      (hp (by decide)) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
      (hp (by decide)) (by positivity) (by positivity)

theorem defect_bound (hk : |k| = c) (hx : |x| ≤ 1) :
    |defect k x| ≤ 50000*(c^4*x^2 + c*|x|^3) := by
  have hc := c_pos
  have h₀ : |1+a| ≤ 2 := by norm_num [a]
  have h₁ : |1+A k x| ≤ 2 := by
    obtain ⟨hl,hu⟩ := A_range hk hx
    exact abs_le.mpr (by constructor <;> linarith)
  have h₂ := H_defect (v_bound hk hx) hx
  have h₃ := v'_bound hk hx
  have h₄ : |v' k x| ≤ 12 := h₃.trans (by linarith [c_small])
  have h₅ := v''_bound hk hx
  obtain ⟨h₆,h₇,h₈⟩ := coarse_d hx
  have h₉ : |d' x| ≤ 24 :=
    h₇.trans ((mul_le_of_le_one_right (by positivity) (abs_power hx 3)).trans
      (by linarith [c_small]))
  obtain ⟨h₁₀,h₁₁⟩ := (H_bounds (v_small hk hx)).2.2
  have e₁ : |(1+a)^2 * (v' k x)^2 *
        ((1+H (v k x))*H'' (v k x) - 2*(H' (v k x))^2)| ≤ 23040*c^4*x^2 := by
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    calc
      _ ≤ 2^2*(12*c)^2*(40*c^2*x^2) := by gcongr
      _ = _ := by ring
  have e₂ : |(1+A k x)*((1+a)*H' (v k x)*v'' k x - d'' x)| ≤ 1008*c*|x|^3 := by
    rw [abs_mul]
    refine (mul_le_mul h₁ (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 2 * (2*2*(96*c*|x|^3) + 120*c*|x|^3) := by gcongr
      _ = _ := by ring
  have e₃ : |d x*(1+a)*H'' (v k x)*(v' k x)^2| ≤ 3456*c*|x|^3 := by
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ (4*c*|x|^3)*2*3*12^2 := by gcongr
      _ = _ := by ring
  have e₄ : |4*(1+a)*H' (v k x)*v' k x*d' x| ≤ 4608*c*|x|^3 := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    calc
      _ ≤ 4*2*2*12*(24*c*|x|^3) := by gcongr
      _ = _ := by ring
  have e₅ : |2*d' x*d' x| ≤ 1152*c*|x|^3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*24*(24*c*|x|^3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₉ (by norm_num)) h₇ (by positivity) (by norm_num)
      _ = _ := by ring
  rw [defect_identity]
  have hh {a b c d e : ℝ} : |a+b-c+d-e| ≤ |a|+|b|+|c|+|d|+|e| := by
    exact (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)
  exact hh.trans (by linarith only [e₁,e₂,e₃,e₄,e₅,
    show 0 ≤ c^4*x^2 by positivity,show 0 ≤ c*|x|^3 by positivity])

def transverseEntry (k x y : ℝ) := 1 + A k x * V'' y
def mixedEntry (k x y : ℝ) := A' k x * V' y
def contribution (k x y : ℝ) :=
  A'' k x * V y - (mixedEntry k x y)^2 / transverseEntry k x y

theorem transverseEntry_bounds (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    3/5 ≤ transverseEntry k x y ∧ transverseEntry k x y ≤ 1651/1000 := by
  obtain ⟨hl,hu⟩ := A_range hk hx
  obtain ⟨hv,hw⟩ := V''_bounds hy
  have hm : 0 ≤ A k x := by linarith
  unfold transverseEntry
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_left hv hm]
  · linarith only [hu,mul_le_mul_of_nonneg_left (hw.trans (sub_le_self _ (sq_nonneg _))) hm]

theorem mixedEntry_bounds (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |mixedEntry k x y| ≤ 64*c*|y| := by
  have hc := c_pos
  rw [mixedEntry,abs_mul]
  exact mul_le_mul (A'_bound hk hx) (V'_bounds hy) (by positivity) (by positivity)

theorem contribution_eq (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    contribution k x y = defect k x * V y / (1+A k x) +
      (A' k x)^2 * (2*V y*transverseEntry k x y - (1+A k x)*(V' y)^2) /
        ((1+A k x)*transverseEntry k x y) := by
  have hp : 0 < 1+A k x := by linarith [(A_range hk hx).1]
  have hq : 0 < transverseEntry k x y := by linarith [(transverseEntry_bounds hk hx hy).1]
  unfold contribution defect mixedEntry
  field_simp
  ring

private theorem defect_near (hk : |k| = c) (hx : |x| ≤ 1) (hr : |x| ≤ r) :
    |defect k x| ≤ c*x^2/100 := by
  have hc := c_pos
  have hs : 50000*(c^4+c*r) ≤ c/100 := by norm_num [c,r]
  calc
    _ ≤ _ := defect_bound hk hx
    _ = 50000*(c^4+c*|x|)*x^2 := by rw [pow_succ |x| 2, sq_abs]; ring
    _ ≤ 50000*(c^4+c*r)*x^2 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

private theorem defect_far (hk : |k| = c) (hx : |x| ≤ 1) (hr : r ≤ |x|) :
    |defect k x| ≤ x^4/100 := by
  have hc := c_pos
  have hs : 50000*c^4 ≤ r^2/200 := by norm_num [c,r]
  have ht : 50000*c ≤ r/200 := by norm_num [c,r]
  have he : |x|^4 = x^4 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hs' : 50000*c^4 ≤ x^2/200 := by
    have := pow_le_pow_left₀ r_pos.le hr 2
    rw [sq_abs] at this
    linarith only [this,hs]
  exact (defect_bound hk hx).trans (by
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg x),
      mul_le_mul_of_nonneg_right (show 50000*c ≤ |x|/200 by linarith only [ht,hr])
        (show 0 ≤ |x|^3 by positivity),he])

private theorem contribution_estimate (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (A' k x)^2*y^4/20 - |defect k x| * y^2 ≤ contribution k x y := by
  obtain ⟨h₀,h₁⟩ := A_range hk hx
  obtain ⟨h₂,h₃⟩ := transverseEntry_bounds hk hx hy
  obtain ⟨h₄,h₅⟩ := V_bounds hy
  have ha : 1 ≤ 1 + A k x := by linarith
  have hp : 0 < 1 + A k x := by linarith
  have hq : 0 < transverseEntry k x y := by linarith
  have h₆ : (1+A k x) * transverseEntry k x y ≤ 4 := by
    nlinarith only [mul_le_mul (show 1+A k x ≤ 2 by linarith only [h₁])
      (show transverseEntry k x y ≤ 2 by linarith only [h₃]) hq.le (by norm_num)]
  have h₇ : |defect k x * V y / (1+A k x)| ≤ |defect k x| * y^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg h₄,abs_of_pos hp]
    exact (div_le_self (by positivity) ha).trans (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _))
  have h₈ : (A' k x)^2*y^4/20 ≤ (A' k x)^2 *
      (2*V y*transverseEntry k x y - (1+A k x)*(V' y)^2) /
        ((1+A k x)*transverseEntry k x y) := by
    rw [le_div_iff₀ (mul_pos hp hq)]
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (show y^4/5 ≤ 2*V y*transverseEntry k x y -
      (1+A k x)*(V' y)^2 from transverse hy (by linarith only [h₁])) (sq_nonneg (A' k x))]
  rw [contribution_eq hk hx hy]
  linarith only [h₈, (abs_le.mp h₇).1]

theorem contribution_lower (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    c^2*y^4/40 - x^4/8 ≤ contribution k x y := by
  refine le_trans ?_ (contribution_estimate hk hx hy)
  rcases le_total |x| r with hr|hr
  · have hm := pow_le_pow_left₀ c_pos.le (A'_lower hk hx hr) 2
    rw [sq_abs] at hm
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ y^4 by positivity),
      mul_le_mul_of_nonneg_right (defect_near hk hx hr) (sq_nonneg y),
      sq_nonneg (x^2 - c*y^2),show 0 ≤ c^2*y^4 by positivity, show 0 ≤ x^4 by positivity]
  · have ht : c^2 ≤ x^4 := by
      have hh := pow_le_pow_left₀ r_pos.le hr 4
      rw [show 4 = 2*2 by rfl,pow_mul |x|,sq_abs,← pow_mul] at hh
      exact (show c^2 ≤ r^4 by norm_num [c,r]).trans hh
    linarith only [mul_le_of_le_one_right (abs_nonneg (defect k x)) (sq_bound hy),
      defect_far hk hx hr, mul_le_of_le_one_right (sq_nonneg c) (fourth_bound hy),ht,
      show 0 ≤ (A' k x)^2*y^4 by positivity,show 0 ≤ x^4 by positivity]

end Milton.P4.Patch.Profile
