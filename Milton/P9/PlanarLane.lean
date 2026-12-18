import Milton.P9.PlanarStress

/-!
# The signed profiles for a diagonal release

Each lane has two separated centers and a prescribed affine tail.
The transverse pair interpolates the two slopes inside a collar.
A second pair at the end of the last negative lane balances the corner.
-/

noncomputable section
namespace Milton.P9.Planar.Diag.Potential
open Milton.Elastic Set Filter Topology
open scoped ContDiff

variable (g : Size)

def lane (σ : Bool) := combine g.ρ (center σ false) (center σ true) 1 (-1/2)
def adjust := combine g.ρ (center true false - 1) (center true true - 1) 1 0
def hinge := combine g.ρ (cross g false) (cross g true) 1 0
def blend (s : ℝ) := hinge g s / s
def remnant (s : ℝ) := s - hinge g s

theorem eta_pos : 0 < η g := one_div_pos.mpr (pow_pos g.mpos _)
theorem eta_mul : η g * g.M ≤ 1 := by
  rw [η,div_mul_eq_mul_div,one_mul,div_le_iff₀ (pow_pos g.mpos _)]
  nlinarith [g.two]

theorem eta_le : η g ≤ 1 := by
  nlinarith [g.two,eta_pos g,eta_mul g]

theorem slope_bound {e : Pt} (he : ∀ i, |e i| ≤ 1) (i : I) (σ β : Bool) :
    |slope g e i σ β| ≤ 2 := by
  have hh : |η g * e i| ≤ 1 := by
    rw [abs_mul,abs_of_pos (eta_pos g)]
    exact (mul_le_of_le_one_right (eta_pos g).le (he i)).trans (eta_le g)
  rw [abs_le] at hh ⊢
  cases σ <;> cases β <;> simp only [slope,sgn,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith

theorem center_lt (σ : Bool) : center σ false < center σ true := by
  cases σ <;> norm_num [center,shift]

theorem cross_lt : cross g false < cross g true := by
  simp only [cross,Bool.false_eq_true,↓reduceIte]
  linarith [g.pos]

theorem lane_low (σ : Bool) {t : ℝ} (ht : t ≤ shift σ + 1/5) : lane g σ t = 0 := by
  apply combine_zero g.rpos (center_lt _)
  simp only [center,Bool.false_eq_true,↓reduceIte,Size.ρ]
  linarith [g.tiny]

theorem lane_high (σ : Bool) {t : ℝ} (ht : shift σ + 3/10 ≤ t) : lane g σ t = t-1/2 := by
  have he : center σ true + g.ρ/2 ≤ t := by
    simp only [center,↓reduceIte,Size.ρ]
    linarith [g.tiny]
  rw [lane,combine_full g.rpos (center_lt _) he]
  ring

theorem lane_ok (σ : Bool) : Lane (lane g σ) := by
  refine ⟨combine_smooth _ _ _ _ _,fun t h => lane_low _ _ ?_,fun t h => lane_high _ _ ?_⟩
  · cases σ <;> norm_num [shift] <;> linarith
  · cases σ <;> norm_num [shift] <;> linarith

@[fun_prop] theorem adjust_smooth : ContDiff ℝ ∞ (adjust g) :=
  combine_smooth _ _ _ _ _

theorem adjust_low {t : ℝ} (ht : t ≤ -3/10) : adjust g t = 0 := by
  apply combine_zero g.rpos (sub_lt_sub_right (center_lt _) _)
  norm_num [center,shift,Size.ρ]
  linarith [g.tiny]

theorem adjust_high {t : ℝ} (ht : -1/5 ≤ t) : adjust g t = t := by
  have hh : center true true - 1 + g.ρ/2 ≤ t := by
    norm_num [center,shift,Size.ρ]
    linarith [g.tiny]
  rw [adjust,combine_full g.rpos (sub_lt_sub_right (center_lt _) _) hh]
  ring

@[fun_prop] theorem hinge_smooth : ContDiff ℝ ∞ (hinge g) :=
  combine_smooth _ _ _ _ _

theorem hinge_low {t : ℝ} (ht : t ≤ g.a) : hinge g t = 0 := by
  apply combine_zero g.rpos (cross_lt g)
  simp only [cross,Bool.false_eq_true,↓reduceIte,Size.ρ]
  linarith [g.pos]

theorem hinge_high {t : ℝ} (ht : 2*g.a ≤ t) : hinge g t = t := by
  have hh : cross g true + g.ρ/2 ≤ t := by
    simp only [cross,↓reduceIte,Size.ρ]
    linarith [g.pos]
  rw [hinge,combine_full g.rpos (cross_lt g) hh]
  ring

theorem blend_low {t : ℝ} (ht : t ≤ g.a) : blend g t = 0 := by
  rw [blend,hinge_low g ht,zero_div]

theorem blend_high {t : ℝ} (ht : 2*g.a ≤ t) : blend g t = 1 := by
  rw [blend,hinge_high g ht,div_self (by linarith [g.pos])]

theorem blend_mul (t : ℝ) : blend g t * t = hinge g t := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [mul_zero,hinge_low g g.pos.le]
  · exact div_mul_cancel₀ _ ht

@[fun_prop] theorem blend_smooth : ContDiff ℝ ∞ (blend g) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : blend g =ᶠ[𝓝 0] fun _ => 0 :=
      (gt_mem_nhds g.pos).mono fun _ h => blend_low g h.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact ((hinge_smooth g).contDiffAt.div contDiffAt_id ht)

@[fun_prop] theorem remnant_smooth : ContDiff ℝ ∞ (remnant g) :=
  contDiff_id.sub (hinge_smooth g)

theorem remnant_low {t : ℝ} (ht : t ≤ g.a) : remnant g t = t := by
  rw [remnant,hinge_low g ht,sub_zero]

theorem remnant_high {t : ℝ} (ht : 2*g.a ≤ t) : remnant g t = 0 := by
  rw [remnant,hinge_high g ht,sub_self]

theorem blend_compl (t : ℝ) : (1 - blend g t) * t = remnant g t := by
  rw [sub_mul,one_mul,blend_mul,remnant]

theorem adjust_scalar : Scalar (adjust g) (Iic 1) :=
  Scalar.left (adjust_smooth g) (fun _ h => adjust_low g h) _

theorem hinge_scalar : Scalar (hinge g) (Iic 0) :=
  Scalar.left (hinge_smooth g) (fun _ h => hinge_low g h) _

theorem blend_scalar : Scalar (blend g) univ :=
  Scalar.tails (blend_smooth g) (fun _ h => blend_low g h) (fun _ h => blend_high g h)
    (by norm_num)

theorem remnant_scalar : Scalar (remnant g) (Ici 0) :=
  Scalar.right (remnant_smooth g) (fun _ h => remnant_high g h) _

end Milton.P9.Planar.Diag.Potential
