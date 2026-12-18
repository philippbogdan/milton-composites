import Milton.P4.PencilRoots
import Milton.P4.Circles
import Milton.P4.Radius

/-!
One dyadic band for the positive part of W. A large perturbation D
is charged directly. Otherwise the six roots force boundary passage.
-/
noncomputable section
namespace Milton.P4
open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β r R : ℝ} {s : Sample (Label b)} {z : ℂ}

def wCenter (R : ℝ) : ℂ := ↑(3*R/2 : ℝ)
def wRadius (R : ℝ) (j : Fin 4) := radius R (R/24) j

theorem wRadius_ge (hR : 0 < R) (j) : 3*R/4 ≤ wRadius R j := by
  unfold wRadius
  linarith [le_radius R (show 0 < R/24 by positivity) j]

theorem w_disk (hR : 0 < R) {j} (hz : ‖z - wCenter R‖ ≤ wRadius R j) :
    R/2 ≤ z.re := by
  have hu := hz.trans (radius_le _ (by positivity) _)
  have hv := Complex.re_le_norm (wCenter R - z)
  rw [norm_sub_rev, Complex.sub_re, wCenter, Complex.ofReal_re] at hv
  unfold wCenter at hu
  linarith

theorem w_below {m : ℝ} (hR : 0 < R) (h₁ : R ≤ m) (h₂ : m ≤ 2*R)
    (hz : ‖(m:ℂ)-z‖ < R/4) (j) : ‖z-wCenter R‖ ≤ wRadius R j := by
  have hx : ‖(m:ℂ)-wCenter R‖ ≤ R/2 := by
    rw [wCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [norm_sub_rev] at hz
  linarith [norm_sub_le_norm_sub_add_norm_sub z (m:ℂ) (wCenter R), wRadius_ge hR j]

theorem small_pencil (hb : 0 < b) (hr : 0 < r) (hr' : r ≤ 1) (hR : r ≤ R)
    (i : Label b) (hi : R ≤ i.high) (hi' : i.high ≤ 2*R)
    (hD : b*‖i.D‖ < r^4*R^2/10^9) :
    ‖pencilDet b (paired i) i.high‖ < (R/4)^6 := by
  have hp := hr.trans_le hR
  have hh := hp.trans_le hi
  let A := (i.high:ℂ) • (1:CMat) - cpx i.W
  let B := (1+(i.high:ℂ)) • A + (b:ℂ) • cpx i.D
  obtain ⟨w,hw,ha⟩ := i.high_probe hh
  have h₁ : 1 + i.high ≤ 3 * (R/r) := by
    rw [← mul_div_assoc, le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hr' hh.le]
  have h₂ : ‖A‖ ≤ 24*(R/r) := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_cpx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    linarith [mul_le_mul_of_nonneg_left cunit_norm_le hh.le, i.W_bound hb]
  have h₃ : ‖B‖ ≤ 100*(R/r)^2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos hb, norm_cpx]
    have hle : b*‖i.D‖ ≤ (R/r)^2 := by
      have hx : r^4 ≤ 1 := pow_le_one₀ hr.le hr'
      have hy : R ≤ R/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hp.le hr')
      linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg R),
        pow_le_pow_left₀ hp.le hy 2, sq_nonneg R]
    linarith [mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity), sq_nonneg (R/r)]
  have h₄ : ‖B*w‖ ≤ b*‖i.D‖ := by
    change A*w = 0 at ha
    unfold B
    rw [add_mul, Matrix.smul_mul, ha, smul_zero, zero_add, Matrix.smul_mul,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    have h := Matrix.frobenius_norm_mul (cpx i.D) w
    rw [hw, norm_cpx, mul_one] at h
    exact mul_le_mul_of_nonneg_left h hb.le
  rw [pencil_label_det i (show 0 < (i.high:ℂ).re from hh)]
  apply lt_of_le_of_lt (det_probe B w hw)
  calc
    _ ≤ 6 * (100*(R/r)^2)^2 * (b*‖i.D‖) := by gcongr
    _ < 6 * (100*(R/r)^2)^2 * (r^4*R^2/10^9) := by gcongr
    _ < (R/4)^6 := by field_simp; norm_num

def wLabel (R : ℝ) (i : Label b) : Prop :=
  i.χ = 0 ∧ R ≤ i.high ∧ i.high ≤ 2*R

def wAssigned (R : ℝ) (j : Fin 4) (i : Label b) : Prop :=
  wLabel R i ∧ ClearOf (fun k => (i.eig k:ℂ)) (wCenter R) (wRadius R j) (R/24)

def wAtom (R : ℝ) (j : Fin 4) (i : Label b) : ℝ :=
  mark (wAssigned R j i) (i.high^2)

def wBand (R : ℝ) (i : Label b) : ℝ := mark (wLabel R i) (i.high^2)

def wCharge (r R : ℝ) (i : Label b) : ℝ := (10^20*b^2/(r^8*R^2)) * offWeight i

theorem wAssigned.off (i : Label b) (h : i.χ = 0) : ‖i.D‖^2 ≤ offWeight i := by
  rw [offWeight, offD, h, sub_zero, one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem w_safe (hb : 0 < b) (hr : 0 < r) (hr' : r ≤ 1) (hR : r ≤ R)
    (j : Fin 4) (i : Label b) (ho : Outside (pencilDet b) (wCenter R) (wRadius R j) (paired i)) :
    wAtom R j i ≤ wCharge r R i := by
  have hp := hr.trans_le hR
  apply mark_le (mul_nonneg (by positivity) (offWeight_nonneg i))
  rintro ⟨⟨hc,hl,hu⟩,_⟩
  have hlarge : r^4*R^2/10^9 ≤ b*‖i.D‖ := by
    by_contra! h
    have he := small_pencil hb hr hr' hR i hl hu h
    obtain ⟨z,hz,hc⟩ := (pencil_factors b (paired i)).near zero_le_one
      (show 0 ≤ R/4 by positivity) (by simpa using he)
    exact ho _ (w_below hp hl hu hc j) hz
  have hsq := pow_le_pow_left₀ (by positivity) hlarge 2
  have hy := mul_le_mul_of_nonneg_left (wAssigned.off i hc) (sq_nonneg b)
  have hw := pow_le_pow_left₀ i.high_nonneg hu 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < r^8 * R^2)]
  linarith only [hsq, hy, mul_le_mul_of_nonneg_right hw (show 0 ≤ r^8*R^2 by positivity),
    mul_nonneg (sq_nonneg b) (offWeight_nonneg i)]

theorem pencil_gap (hb : 0 < b) (hp : 0 < R) (hz : R/2 ≤ z.re)
    (i : Label b) (w : CMat) (hw : ‖w‖ = 1)
    (hk : ∀ k, R/24 ≤ ‖z - (i.eig k:ℂ)‖) :
    R/24 ≤ ‖pencil z i * w‖ + 2*b/R*‖i.D‖ := by
  have hz' : 0 < z.re := by linarith
  have hx : ‖(b:ℂ)/(1+z)‖ ≤ 2*b/R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
      div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_add_pos hz')) hp]
    linarith [mul_le_mul_of_nonneg_left (one_add_re_le z) hb.le,
      mul_le_mul_of_nonneg_left hz hb.le]
  apply (i.W_distance (by positivity) hk w hw).trans
  have he : (z • (1:CMat) - cpx i.W) * w =
      pencil z i * w - ((b:ℂ)/(1+z)) • (cpx i.D*w) := by
    rw [pencil, add_mul, Matrix.smul_mul, add_sub_cancel_right]
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  have hm := Matrix.frobenius_norm_mul (cpx i.D) w
  rw [norm_cpx, hw, mul_one] at hm
  exact add_le_add le_rfl (mul_le_mul hx hm (norm_nonneg _) (by positivity))

theorem w_hit_point (hb : 0 < b) (hp : 0 < R) (j : Fin 4)
    (hz : ‖z-wCenter R‖ = wRadius R j) (w : CMat) (hw : ‖w‖ = 1)
    (i : Label b) :
    wAtom R j i ≤ 20000 * (‖pencil z i*w‖^2 + b^2/R^2 * offWeight i) := by
  have hW := offWeight_nonneg i
  apply mark_le (by positivity)
  rintro ⟨⟨hc,_,hu⟩,hk⟩
  have hgap := pencil_gap hb hp (w_disk hp hz.le) i w hw (hk z hz)
  have hsq := pow_le_pow_left₀ (by positivity) hgap 2
  have hy : (2*b/R*‖i.D‖)^2 ≤ 4*(b^2/R^2 * offWeight i) := by
    rw [mul_pow, div_pow, mul_pow, mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left (wAssigned.off i hc)
      (by positivity : 0 ≤ b^2/R^2)]
  have ha := sq_nonneg (‖pencil z i*w‖ - 2*b/R*‖i.D‖)
  linarith only [hsq, hy, ha, pow_le_pow_left₀ i.high_nonneg hu 2,
    sq_nonneg ‖pencil z i*w‖, mul_nonneg (by positivity : 0 ≤ b^2/R^2) hW]

theorem w_hit (hs : Layer t s) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 < R) (j : Fin 4)
    (hh : OnCircle (pencilDet b) (wCenter R) (wRadius R j) (s.E paired)) :
    s.E (wAtom R j) ≤ s.E (wCharge r R) := by
  obtain ⟨z,hz,he⟩ := hh
  have hd := w_disk hp hz.le
  have hz' : 0 < z.re := by linarith
  obtain ⟨w,hw,hv⟩ := pencil_mean_probe s hz' he
  have h := hs.pencil_le hb ht ht' hz' hw hv
  have hu := hs.laws.valid
  have hc := hu.mono (w_hit_point hb hp j hz w hw)
  rw [E_mul, E_add, E_mul] at hc
  have hn := hu.nonneg (f := fun i => ‖pencil z i*w‖^2) (fun i => sq_nonneg _)
  have hj : s.E (fun i => ‖pencil z i*w‖^2) ≤ 432 * (b^2/R^2 * s.E offWeight) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < R^2)]
    linarith only [h, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) hn]
  have hW := hu.nonneg offWeight_nonneg
  unfold wCharge
  rw [E_mul]
  apply hc.trans
  calc
    _ ≤ (10^20*b^2/R^2)*s.E offWeight := by
      rw [mul_div_assoc]
      linarith only [hj, mul_nonneg (by positivity : 0 ≤ b^2/R^2) hW]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_of_le_one_left (sq_nonneg R) (pow_le_one₀ hr.le hr'))

theorem Control.w_band (h : Control t β s)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : r ≤ R) :
    s.E (wBand R) ≤ 4 * ((10^20*b^2/(r^8*R^2))*s.E offWeight) := by
  have hp := hr.trans_le hR
  apply h.valid.cover_four (G := wAtom R) (fun _ _ => mark_nonneg _ (sq_nonneg _))
  · intro i
    obtain ⟨j,hj⟩ := clear_circle (fun k => (i.eig k:ℂ)) (wCenter R) R
      (show 0 < R/24 by positivity)
    refine ⟨j, ?_⟩
    apply mark_le (mark_nonneg _ (sq_nonneg _))
    intro hi
    exact (mark_eq (show wAssigned R j i from ⟨hi,hj⟩) _).ge
  intro j
  rw [← E_mul]
  change _ ≤ s.E (wCharge r R)
  apply Sample.cut_le (data := paired) (Layer.hereditary t)
    ((pencil_family b).passage (wCenter R) (show 0 ≤ wRadius R j by linarith [wRadius_ge hp j]))
    _ _ h.layer
  · intro z hz
    exact h.pencil_start (by linarith [w_disk hp hz])
  · exact fun i _ hx => w_safe h.hb hr hr' hR j i hx
  · exact fun u hu hx => w_hit hu h.hb h.htpos.le (by linarith [h.ht']) hr hr' hp j hx

end Milton.P4
