import Milton.P4.Field

/-!
A relaxation by jump identities. Every tree of arbitrary directions
gives such a law. All estimates are proved on this larger class.
-/
noncomputable section
namespace Milton.P4
open Matrix Label
open scoped Matrix.Norms.Frobenius

variable {b t : ℝ}

structure Jumps (t : ℝ) (l r : Sample (Label b)) : Prop where
  wz : Sample.Jump l r W Z
  dz : Sample.Jump l r D Z
  wj : Sample.Jump l r W (J t)
  dj : Sample.Jump l r D (J t)
  minors : area (l.E D - r.E D) = 0

def Layer (t : ℝ) : Sample (Label b) → Prop
  | .atom _ => True
  | .mix θ l r => 0 ≤ θ ∧ θ ≤ 1 ∧ Layer t l ∧ Layer t r ∧ Jumps t l r

structure Balanced (t : ℝ) (s : Sample (Label b)) : Prop where
  layer : Layer t s
  w : s.E W = 0
  d : s.E D = 0

structure Laws (t : ℝ) (s : Sample (Label b)) : Prop where
  valid : s.Valid
  wz : s.Work W Z
  dz : s.Work D Z
  wj : s.Work W (J t)
  dj : s.Work D (J t)
  minors : s.E (fun i => area i.D) = area (s.E D)

variable {s : Sample (Label b)}

theorem Layer.hereditary (t : ℝ) : Sample.Hereditary (Layer (b := b) t) := by
  intro θ l r h
  rcases h with ⟨hθ, hθ', hl, hr, hj⟩
  exact ⟨hθ, hθ', hl, hr, fun _ hz => ⟨hz.1, hz.2, hl, hr, hj⟩⟩

theorem Layer.laws (h : Layer t s) : Laws t s := by
  induction s with
  | atom i => exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩
  | mix θ l r il ir =>
    rcases h with ⟨hθ, hθ', hl, hr, hj⟩
    specialize il hl
    specialize ir hr
    refine ⟨⟨hθ,hθ',il.valid,ir.valid⟩, il.wz.mix ir.wz hj.wz θ,
      il.dz.mix ir.dz hj.dz θ, il.wj.mix ir.wj hj.wj θ, il.dj.mix ir.dj hj.dj θ, ?_⟩
    rw [Sample.E_mix, Sample.E, il.minors, ir.minors, area_mix _ _ θ hj.minors]

theorem Layer.yj (h : Layer t s) : s.Work (Y t) (J t) := by
  unfold Y
  exact ((Sample.Work.const_left _ _ _).sub_left
    (h.laws.wj.smul_left b⁻¹)).add_left h.laws.dj

theorem Layer.yz (h : Layer t s) : s.Work (Y t) Z := by
  unfold Y
  exact ((Sample.Work.const_left _ _ _).sub_left
    (h.laws.wz.smul_left b⁻¹)).add_left h.laws.dz

theorem Layer.w_variance (h : Layer t s) :
    s.E (fun i => ‖i.W - s.E W‖^2) = s.E χ * (1 - s.E χ) := by
  rw [Sample.variance]
  have hw := h.laws.wz.dot_eq
  rw [E_Z, dot_sub, dot_smul, dot_one, dot_self, E_tr] at hw
  have hu (i : Label b) : dot i.W i.Z = b * i.χ - ‖i.W‖^2 := by
    rw [Z, dot_sub, dot_smul, dot_one, dot_self, tr_eq]
    have hi := i.χ_sq
    linarith
  simp only [hu, Sample.E_sub, Sample.E_mul] at hw
  linarith

theorem Layer.w_variance_le (h : Layer t s) :
    s.E (fun i => ‖i.W - s.E W‖^2) ≤ 1 := by
  rw [h.w_variance]
  nlinarith [sq_nonneg (s.E χ - 1/2)]

theorem Layer.wd_cov (h : Layer t s) :
    s.E (fun i => (i.W - s.E W) * (i.D - s.E D)) =
      s.E (fun i => i.χ • i.D) - s.E χ • s.E D := by
  have hw := h.laws.dz.symm
  unfold Sample.Work at hw
  rw [E_Z] at hw
  simp only [Z, transpose_sub, transpose_smul, transpose_one, symm, E_symm, sub_mul,
    Matrix.smul_mul, one_mul, Sample.E_sub] at hw
  simp only [sub_mul, mul_sub, Sample.E_sub, Sample.E_mulMat, Sample.E_mulMat_right,
    Sample.E_const]
  rw [sub_self, sub_zero]
  rw [sub_eq_iff_eq_add] at hw
  rw [sub_eq_iff_eq_add]
  exact by
    rw [hw]
    abel

theorem Layer.ww_cov (h : Layer t s) :
    s.E (fun i => (i.W - s.E W) * (i.W - s.E W)) =
      s.E (fun i => i.χ • i.W) - s.E χ • s.E W := by
  have hw := h.laws.wz.symm
  unfold Sample.Work at hw
  rw [E_Z] at hw
  simp only [Z, transpose_sub, transpose_smul, transpose_one, symm, E_symm, sub_mul,
    Matrix.smul_mul, one_mul, Sample.E_sub] at hw
  simp only [sub_mul, mul_sub, Sample.E_sub, Sample.E_mulMat, Sample.E_mulMat_right,
    Sample.E_const]
  rw [sub_self, sub_zero]
  rw [sub_eq_iff_eq_add] at hw
  rw [sub_eq_iff_eq_add]
  exact by
    rw [hw]
    abel

theorem Balanced.valid (h : Balanced t s) : s.Valid := h.layer.laws.valid

theorem Balanced.frac (h : Balanced t s) : s.E χ = 1-b := by
  have htr := E_tr s
  rw [h.w, trace_zero] at htr
  exact sub_eq_zero.mp htr.symm

theorem Balanced.w_norm (h : Balanced t s) :
    s.E (fun i => ‖i.W‖^2) = (1-b)*b := by
  have hw := h.layer.w_variance
  simp only [h.w, sub_zero, h.frac] at hw
  rw [hw]
  ring

theorem Balanced.y (h : Balanced t s) : s.E (Y t) = t • (1:Mat) := by
  simp only [E_Y, h.w, h.d, smul_zero, sub_zero, add_zero]

theorem Balanced.j (h : Balanced t s) : s.E (J t) = s.E (fun i => i.χ • Y t i) := by
  rw [E_J, h.d, smul_zero, add_zero]

end Milton.P4
