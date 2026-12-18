import Milton.P4.Profile
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Bounds for the one-variable factors in the periodic potential

The longitudinal polynomial has quartic contact at zero. The transverse
profile gives a fourth-order remainder after the Schur complement.
-/

noncomputable section
namespace Milton.P4.Patch.Profile

theorem c_pos : 0 < c := by norm_num [c]
theorem c_small : c ≤ 1/1000 := by norm_num [c]
theorem r_pos : 0 < r := by norm_num [r]
theorem r_small : r ≤ 1/10 := by norm_num [r]

variable {x y k z u : ℝ}

theorem abs_power (hx : |x| ≤ 1) (n : ℕ) : |x|^n ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx n

theorem sq_bound (hx : |x| ≤ 1) : x^2 ≤ 1 :=
  (sq_abs x) ▸ abs_power hx 2

theorem fourth_bound (hx : |x| ≤ 1) : x^4 ≤ 1 := by
  simpa only [← pow_mul, show 2*2 = (4:ℕ) by decide] using
    (pow_le_one₀ (sq_nonneg x) (sq_bound hx) (n := 2))

theorem V_bounds (hy : |y| ≤ 1) : 0 ≤ V y ∧ V y ≤ y^2 := by
  have h₀ := sq_nonneg y
  have h₁ := sq_bound hy
  have hz : 0 ≤ 1-y^2 := sub_nonneg.mpr h₁
  have hu : 1-y^2 ≤ 1 := sub_le_self _ h₀
  have hh (n : ℕ) : (1-y^2)^n ≤ 1 := pow_le_one₀ hz hu
  unfold V
  constructor
  · linarith only [hh 5]
  · have he : 1 - (1-y^2)^5 =
        y^2 * (1+(1-y^2)+(1-y^2)^2+(1-y^2)^3+(1-y^2)^4) := by ring
    have ha : 1 + (1-y^2) + (1-y^2)^2 + (1-y^2)^3 + (1-y^2)^4 ≤ 10 := by
      linarith only [hu, hh 2, hh 3, hh 4]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ha h₀]

theorem V'_bounds (hy : |y| ≤ 1) : |V' y| ≤ |y| := by
  have hu : (1-y^2)^4 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (sq_bound hy))
    (sub_le_self _ (sq_nonneg _))
  rw [V', abs_mul, abs_of_nonneg (show 0 ≤ (1-y^2)^4 by positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

theorem V''_bounds (hy : |y| ≤ 1) : -3/5 ≤ V'' y ∧ V'' y ≤ 1-y^2 := by
  have h₀ : 0 ≤ 1-y^2 := sub_nonneg.mpr (sq_bound hy)
  have h₁ : 1-y^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have h₂ := mul_nonneg (sq_nonneg (3*y^2-1))
    (show 0 ≤ 27*(1-y^2)^2 + 12*(1-y^2) + 4 by positivity)
  unfold V''
  constructor
  · linarith only [h₂]
  · exact (mul_le_of_le_one_right (pow_nonneg h₀ _) (by nlinarith only [sq_nonneg y])).trans
      (pow_le_of_le_one h₀ h₁ (by decide))

private theorem monotone_profile (t : ℝ) (_ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (1-t)^(n+1) * (1+((n:ℝ)+1)*t) ≤ (1-t)^n * (1+(n:ℝ)*t) := by
  rw [pow_succ]
  linarith only [show 0 ≤ (1-t)^n * ((n:ℝ)+1)*t^2 from
    mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht') _) (by positivity)) (sq_nonneg t)]

theorem R''_bounds (hx : |x| ≤ 1) : x^4 ≤ R'' x ∧ R'' x ≤ 327/200 := by
  have hz : 0 ≤ 1-x^2 := sub_nonneg.mpr (sq_bound hx)
  have he (n : ℕ) : (1-x^2)^(n+1) * (1+((n:ℝ)+1)*x^2) ≤ 1-x^4 := by
    induction n with
    | zero => norm_num; exact le_of_eq (by ring)
    | succ n ih =>
      have h := monotone_profile (x^2) (sq_nonneg _) (sq_bound hx) (n+1)
      push_cast at h ⊢
      exact h.trans ih
  have hh := he 9
  norm_num at hh
  unfold R''
  constructor
  · linarith only [hh, show 0 ≤ x^4 by positivity]
  · linarith only [show 0 ≤ (1-x^2)^10 * (1+10*x^2) by positivity]

/-- A Bernstein expansion, after extracting the factor y⁴. -/
theorem transverse (hy : |y| ≤ 1) (hu : u ≤ 2/3) :
    y^4/5 ≤ 2*V y*(1 + u * V'' y) - (1+u)*(V' y)^2 := by
  let s := y^2
  let t := 1-s
  have hs : 0 ≤ s := sq_nonneg _
  have ht : 0 ≤ t := sub_nonneg.mpr (sq_bound hy)
  have h₀ : 0 ≤ 29/5-6*u := by linarith
  have h₁ : 0 ≤ 73/5-14*u := by linarith
  have h₂ : 0 ≤ 104/5-15*u := by linarith
  have h₃ : 0 ≤ 91/5-39/5*u := by linarith
  have h₄ : 0 ≤ 49/5-8/5*u := by linarith
  have h : 0 ≤ s^2 * ((29/5-6*u) * t^7 + (73/5-14*u) * s*t^6 +
      (104/5-15*u) * s^2*t^5 + (91/5-39/5*u) * s^3*t^4 +
      (49/5-8/5*u) * s^4*t^3 + 3*s^5*t^2 + 2/5*s^6*t) := by positivity
  unfold t s at h
  unfold V V' V''
  linarith only [h]

theorem v_bound (hk : |k| = c) (hx : |x| ≤ 1) : |v k x| ≤ c * |x| := by
  have hc := c_pos
  have h : |1-x^4| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (fourth_bound hx))]
    exact sub_le_self _ (by positivity)
  rw [v,abs_mul,abs_mul,hk,abs_pow]
  exact mul_le_of_le_one_right (by positivity) (abs_power h 3)

theorem v'_bound (hk : |k| = c) (hx : |x| ≤ 1) : |v' k x| ≤ 12*c := by
  have hc := c_pos
  have h₀ : 0 ≤ x^4 := by positivity
  have h₁ := fourth_bound hx
  have h₂ : |1-13*x^4| ≤ 12 := abs_le.mpr (by constructor <;> linarith)
  have h₃ : |(1-x^4)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self _ h₀)
  rw [v',abs_mul,abs_mul,hk,mul_comm 12]
  exact (mul_le_mul (mul_le_of_le_one_right hc.le h₃) h₂ (abs_nonneg _) hc.le)

theorem v'_near (hk : |k| = c) (hx : |x| ≤ 1) : |v' k x - k| ≤ 15*c*x^4 := by
  have hc := c_pos
  have h₀ : 0 ≤ x^4 := by positivity
  have h₁ := fourth_bound hx
  have h₂ : |2-x^4 + 13*(1-x^4)^2| ≤ 15 := by
    have hh : (1-x^4)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self _ h₀)
    exact abs_le.mpr (by constructor <;> linarith [sq_nonneg (1-x^4)])
  rw [show v' k x - k = -(2-x^4+13*(1-x^4)^2)*k*x^4 by unfold v'; ring,
    abs_mul,abs_mul,abs_neg,hk,abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hc.le) h₀

theorem v''_bound (hk : |k| = c) (hx : |x| ≤ 1) : |v'' k x| ≤ 96*c*|x|^3 := by
  have hc := c_pos
  have h₀ : 0 ≤ x^4 := by positivity
  have h₁ := fourth_bound hx
  have h₂ : |-60+156*x^4| ≤ 96 := abs_le.mpr (by constructor <;> linarith)
  have h₃ : |1-x^4| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact sub_le_self _ h₀
  simp only [v'',abs_mul,abs_pow,hk]
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) h₃) h₂
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem d_bounds (hx : |x| ≤ 1) : c^2*x^6 ≤ d x ∧ d x ≤ 4*c^2*|x|^6 := by
  have h₁ := sq_bound hx
  rw [d,show |x|^6 = x^6 by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^6)]]
  constructor
  · exact le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [show 4*c^2*x^6 = c^2*x^6 * 4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (by positivity)

theorem d'_bound (hx : |x| ≤ 1) : |d' x| ≤ 24*c^2*|x|^5 := by
  rw [d',abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 24*c^2),
    abs_of_nonneg (sub_nonneg.mpr (sq_bound hx))]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))

theorem d''_bound (hx : |x| ≤ 1) : |d'' x| ≤ 120*c^2*|x|^4 := by
  have h : |5 - 7*x^2| ≤ 5 := abs_le.mpr (by constructor <;> linarith [sq_nonneg x,sq_bound hx])
  rw [d'',abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 24*c^2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by apply le_of_eq; ring)

theorem v_small (hk : |k| = c) (hx : |x| ≤ 1) : |v k x| ≤ c :=
  (v_bound hk hx).trans (mul_le_of_le_one_right c_pos.le hx)

theorem H_bounds (hu : |u| ≤ c) :
    |H u| ≤ 3*c ∧ 9/10 ≤ H' u ∧ |H' u| ≤ 2 ∧ |H'' u| ≤ 3 := by
  have h₀ := c_pos
  have h₁ := c_small
  have hl : |u| ≤ 1 := by linarith
  have hs : |u|^2 ≤ |u| := pow_le_of_le_one (abs_nonneg _) hl (by decide)
  have ht : |u|^3 ≤ |u| := pow_le_of_le_one (abs_nonneg _) hl (by decide)
  have he := abs_le.mp hu
  have hh : u^2 ≤ c := by simpa only [sq_abs] using hs.trans hu
  unfold H H' H''
  refine ⟨?_, by linarith [sq_nonneg u], ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    have hw := abs_add_le u (u^2)
    rw [abs_pow] at hw ⊢
    linarith only [ht, hs, hu, hw]
  · exact abs_le.mpr (by constructor <;> linarith [sq_nonneg u])
  · exact abs_le.mpr (by constructor <;> linarith)

theorem A_bound (hk : |k| = c) (hx : |x| ≤ 1) : |A k x - a| ≤ 1/1000 := by
  have hh := (H_bounds (v_small hk hx)).1
  have hd : |d x| ≤ 4*c^2 := by
    rw [abs_of_nonneg ((show 0 ≤ c^2*x^6 by positivity).trans (d_bounds hx).1)]
    exact (d_bounds hx).2.trans (mul_le_of_le_one_right (by positivity) (abs_power hx 6))
  rw [show A k x - a = (1+a)*H (v k x)-d x by unfold A; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < 1+a by norm_num [a])]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num [a])) hd).trans
    (by norm_num [a,c])

theorem A_range (hk : |k| = c) (hx : |x| ≤ 1) :
    649/1000 ≤ A k x ∧ A k x ≤ 651/1000 := by
  have h := abs_le.mp (A_bound hk hx)
  unfold a at h
  constructor <;> linarith only [h]

theorem A'_bound (hk : |k| = c) (hx : |x| ≤ 1) : |A' k x| ≤ 64*c := by
  have hc := c_pos
  have hh := (H_bounds (v_small hk hx)).2.2.1
  have hd := (d'_bound hx).trans (mul_le_of_le_one_right (by positivity) (abs_power hx 5))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu : |1+a| ≤ 2 := by norm_num [a]
  refine (add_le_add (mul_le_mul (mul_le_mul hu hh (abs_nonneg _) (by norm_num))
    (v'_bound hk hx) (abs_nonneg _) (by norm_num)) hd).trans ?_
  norm_num [c]

theorem A'_lower (hk : |k| = c) (hx : |x| ≤ 1) (hr : |x| ≤ r) : c ≤ |A' k x| := by
  have hc := c_pos
  have hh := (H_bounds (v_small hk hx)).2.1
  have hd := (d'_bound hx).trans (mul_le_of_le_one_right (by positivity) (abs_power hx 5))
  have ht : x^4 ≤ r^4 := by
    simpa only [← abs_pow,abs_of_nonneg (show 0 ≤ x^4 by positivity)]
      using pow_le_pow_left₀ (abs_nonneg x) hr 4
  have hv : 9/10 * c ≤ |v' k x| := by
    have hh' := (v'_near hk hx).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have h := abs_sub_abs_le_abs_sub k (v' k x)
    rw [hk,abs_sub_comm] at h
    have hsmall : 15*c*r^4 ≤ c/10 := by norm_num [c,r]
    linarith only [h,hh',hsmall]
  have hh' : 9/10 ≤ |H' (v k x)| := hh.trans (le_abs_self _)
  have he := abs_sub_abs_le_abs_sub ((1+a)*H' (v k x)*v' k x) (d' x)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num [a] : 0 < 1+a)] at he
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1+a by norm_num [a]))
    hv (by positivity) (mul_nonneg (show 0 ≤ 1+a by norm_num [a]) (abs_nonneg _))
  have hf : c ≤ (1+a)*(9/10)*(9/10*c)-24*c^2 := by norm_num [c,a]
  unfold A'
  linarith only [hf,hw,he,hd]

theorem A''_bound (hk : |k| = c) (hx : |x| ≤ 1) : |A'' k x| ≤ 2000*c := by
  have hc := c_pos
  have hh := (H_bounds (v_small hk hx)).2.2
  have hd := (d''_bound hx).trans (mul_le_of_le_one_right (by positivity) (abs_power hx 4))
  have hv := (v''_bound hk hx).trans (mul_le_of_le_one_right (by positivity) (abs_power hx 3))
  have hh' : |1+a| ≤ 2 := by norm_num [a]
  unfold A''
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul hh' (abs_add_le _ _) (abs_nonneg _) (by norm_num)) hd).trans ?_
  rw [abs_mul,abs_mul _ (v'' k x),abs_pow]
  refine (le_trans (b := 2 * (3 * (12*c)^2 + 2 * (96*c)) + 120*c^2) ?_ (by norm_num [c]))
  gcongr
  · exact hh.2
  · exact v'_bound hk hx
  · exact hh.1

end Milton.P4.Patch.Profile
