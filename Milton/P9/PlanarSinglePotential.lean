import Milton.P9.PlanarDiagonal
import Milton.P9.PlanarLineRigid
import Milton.P9.PlanarCorner

/-!
# Airy potential retaining one planar stress

A single oblique bar crosses each side of a collar. The small change
of their slopes gives an affine mismatch at the opposite end. The
same vertex correction resolves it for both faces.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

def Good (S : V 2) := ∀ i, p S i ≠ 0 ∧ p S i + t S ≠ 0
def sizeBound (S : V 2) := 2 + (|t S|+1)/step S

variable (g : Size) {S : V 2} {B : ℝ}

theorem Good.step_pos (hs : Good S) : 0 < step S := by
  exact lt_min (lt_min one_pos (half_pos (abs_pos.mpr (hs _).1)))
    (half_pos (abs_pos.mpr (hs _).1))

theorem Good.two (hs : Good S) : 2 ≤ sizeBound S := by
  have hp := hs.step_pos
  unfold sizeBound
  exact le_add_of_nonneg_right (by positivity)

theorem Good.eta_pos (hs : Good S) : 0 < η g S := div_pos hs.step_pos (pow_pos g.mpos 2)

theorem Good.eta_le (hs : Good S) : η g S ≤ step S :=
  div_le_self hs.step_pos.le (by nlinarith [g.two])

theorem step_le (S : V 2) (i : I) : step S ≤ |p S i|/2 := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem step_one (S : V 2) : step S ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)

theorem Good.pivot (hs : Good S) (i : I) : step S ≤ |p S i-η g S| := by
  have ht := abs_sub_abs_le_abs_sub (p S i) (η g S)
  rw [abs_of_pos (hs.eta_pos g)] at ht
  linarith [step_le S i,hs.eta_le g]

theorem Good.slopes (hs : Good S) (i : I) (β : Bool) : |slope g S i β| ≤ sizeBound S := by
  have h : (|t S|+1)/step S ≤ sizeBound S := by unfold sizeBound; linarith
  apply le_trans _ h
  cases β
  · simp only [slope,Bool.false_eq_true,↓reduceIte,abs_div]
    apply div_le_div₀ (by positivity) _ hs.step_pos (hs.pivot g i)
    have ht := abs_add_le (t S) (η g S)
    rw [abs_of_pos (hs.eta_pos g)] at ht
    linarith [step_one S,hs.eta_le g]
  · simp only [slope,↓reduceIte,abs_div]
    exact div_le_div₀ (by positivity) (by linarith) hs.step_pos
      (by linarith [step_le S i,hs.step_pos])

theorem Good.allowed (hs : Good S) (h : 20*sizeBound S*g.a ≤ 1/100) :
    Allowed g S (sizeBound S) := by
  refine ⟨hs.two,h,hs.eta_pos g,fun i => ⟨(hs i).1,(hs i).2,?_⟩,hs.slopes g⟩
  exact abs_pos.mp (hs.step_pos.trans_le (hs.pivot g i))

def lane := beam g.ρ (1/2)

theorem lane_ok : Lane (lane g) := by
  refine ⟨beam_smooth ..,fun r hr => beam_zero g.rpos ?_,fun r hr => beam_full g.rpos ?_⟩ <;>
    unfold Size.ρ <;> linarith [g.tiny]

theorem stairs_flat (k : ℕ) {r : ℝ} (hr : |r-k| ≤ 1/6) :
    stairs (lane g) r = k*r-(k:ℝ)^2/2 := by
  have hh : -1/6 ≤ r-↑(k:ℤ) ∧ r-↑(k:ℤ) ≤ 7/6 := by
    rw [abs_le] at hr
    push_cast
    constructor <;> linarith
  rw [(lane_ok g).stairs_formula k hh.1 hh.2]
  push_cast
  rw [(lane_ok g).low _ (abs_le.mp hr).2,add_zero]

variable (S)
def jump (β : Bool) := if β then 0 else η g S
def weight (i : I) (β : Bool) := p S i - jump g S β
def path (i : I) (β : Bool) := transverse i (slope g S i β)
def through (i : I) (β : Bool) (x : Pt) :=
  weight g S i β * stairs (lane g) (path g S i β x)
def side (i : I) (β : Bool) (x : Pt) := through g S i β x - quad S x

def endFix (i : I) (x : Pt) :=
  Z g S (x-g.period (perp i)) - (1-C g (x i))*D g S (x-g.period (perp i))

def chart (i : I) (x : Pt) :=
  (1-C g (x i))*side g S i false x + C g (x i)*side g S i true x +
    Z g S x + endFix g S i x

def vertex (x : Pt) := -quad S x + Z g S x

theorem sm_through (i : I) (β : Bool) : ContDiff ℝ ∞ (through g S i β) :=
  contDiff_const.mul ((lane_ok g).stairs_smooth.comp (transverse_smooth _ _))

theorem sm_side (i : I) (β : Bool) : ContDiff ℝ ∞ (side g S i β) :=
  (sm_through g S i β).sub (quad_smooth S)

theorem sm_C_axis (i : I) : ContDiff ℝ ∞ (fun x : Pt => C g (x i)) :=
  (sm_C g).comp (by fun_prop : ContDiff ℝ ∞ (fun x : Pt => x i))

theorem sm_fix (i : I) : ContDiff ℝ ∞ (endFix g S i) :=
  ((sm_Z g S).comp (contDiff_id.sub contDiff_const)).sub
    ((contDiff_const.sub (sm_C_axis g i)).mul
      ((sm_D g S).comp (contDiff_id.sub contDiff_const)))

theorem sm_chart (i : I) : ContDiff ℝ ∞ (chart g S i) :=
  ((((contDiff_const.sub (sm_C_axis g i)).mul (sm_side g S i false)).add
    ((sm_C_axis g i).mul (sm_side g S i true))).add (sm_Z g S)).add (sm_fix g S i)

theorem end_zero (i : I) (x : Pt) (hx : x (perp i) ≤ g.M+g.a/2) :
    endFix g S i x = 0 := by
  rw [endFix,Z_low g S (perp i) _ (by simp [Size.period]; linarith),perp_perp]
  have he : g.period (perp i) i = 0 := by fin_cases i <;> simp [Size.period,xy]
  simp only [Pi.sub_apply,he,sub_zero,sub_self]

variable {S} {g} {x : Pt}

theorem pivot_slope (ha : Allowed g S B) (i : I) (β : Bool) :
    weight g S i β * slope g S i β = t S + jump g S β := by
  cases β
  · simp only [jump,weight,slope,Bool.false_eq_true,↓reduceIte]
    exact mul_div_cancel₀ _ (ha.pivot i).2.2
  · simp only [jump,weight,slope,↓reduceIte,sub_zero,add_zero]
    exact mul_div_cancel₀ _ (ha.pivot i).1

theorem cross_small (ha : Allowed g S B) (i : I) (β : Bool) (hs : |x i| ≤ g.w) :
    |slope g S i β*x i| ≤ 1/100 := by
  rw [abs_mul]
  have h := mul_le_mul (ha.slopes i β) hs (abs_nonneg _) (show 0 ≤ B by linarith [ha.two])
  unfold Size.w at h
  linarith [ha.small,mul_pos (show 0 < B by linarith [ha.two]) g.pos]

theorem path_near (ha : Allowed g S B) (i : I) (β : Bool)
    (hs : |x i| ≤ g.w) {r : ℝ} (hr : |x (perp i)-r| ≤ 1/7) :
    |path g S i β x - r| ≤ 1/6 := by
  rw [path,transverse,sub_right_comm]
  exact (abs_sub _ _).trans (by linarith [cross_small ha i β hs])

theorem side_front (ha : Allowed g S B) (i : I) (β : Bool)
    (hs : |x i| ≤ g.w) (hr : |x (perp i)| ≤ 1/7) :
    side g S i β x = -quad S x := by
  have h : stairs (lane g) (path g S i β x) = 0 := by
    simpa using stairs_flat g 0 (show |path g S i β x - ((0:ℕ):ℝ)| ≤ 1/6 by
      simpa using path_near ha i β hs (r := 0) (by simpa using hr))
  rw [side,through,h,mul_zero,zero_sub]

theorem D_face (g : Size) (S : V 2) (i : I) (x : Pt) :
    D g S (x-g.period (perp i)) = -η g S*g.M*(x i + x (perp i) - g.M/2) := by
  fin_cases i <;> simp [D,Size.period,xy] <;> ring_nf <;> simp

theorem side_back (ha : Allowed g S B) (i : I) (β : Bool)
    (hs : |x i| ≤ g.w) (hr : |x (perp i)-g.M| ≤ 1/7) :
    side g S i β x =
      -quad S (x-g.period (perp i)) + if β then 0 else D g S (x-g.period (perp i)) := by
  have h : stairs (lane g) (path g S i β x) =
      g.M * path g S i β x - g.M^2/2 := stairs_flat g g.n (path_near ha i β hs hr)
  rw [side,through,h,Diag.Potential.quad_step,D_face]
  have hp := pivot_slope ha i β
  change _ - _ = -(quad S x - p S i*(g.M*x (perp i)-g.M^2/2) +
    g.M*t S*x i) + _
  unfold path transverse
  cases β <;> simp only [weight,jump,Bool.false_eq_true,↓reduceIte] at hp ⊢ <;>
    linear_combination -(g.M*x i)*hp

theorem front (ha : Allowed g S B) (i : I) (hs : |x i| ≤ g.w)
    (hr : |x (perp i)| ≤ 1/7) : chart g S i x = vertex g S x := by
  rw [chart,side_front ha i false hs hr,side_front ha i true hs hr,
    end_zero g S i x (by linarith [(abs_le.mp hr).2,g.two,g.pos]),vertex]
  ring

theorem back (ha : Allowed g S B) (i : I) (hs : |x i| ≤ g.w)
    (hr : |x (perp i)-g.M| ≤ 1/7) : chart g S i x = vertex g S (x-g.period (perp i)) := by
  rw [chart,side_back ha i false hs hr,side_back ha i true hs hr,
    Z_high g S (perp i) _ (by linarith [(abs_le.mp hr).1,g.two,g.tiny]),endFix,vertex]
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

theorem corners (ha : Allowed g S B) : g.Corners (chart g S) (vertex g S) := by
  intro i k x hs hr
  have hw : g.w ≤ 1/7 := by unfold Size.w; linarith [g.tiny]
  cases k
  · rw [Size.move_no] at hr ⊢
    exact front ha i hs (hr.trans hw)
  · rw [Size.move_yes] at hr ⊢
    exact back ha i hs (by simpa [Size.period] using hr.trans hw)

end Milton.P9.Planar.Single
