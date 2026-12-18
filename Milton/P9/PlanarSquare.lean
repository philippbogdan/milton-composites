import Milton.P9.Orbit
import Milton.P9.Bars
import Mathlib.Tactic.IntervalCases

/-! Square coordinates and a smooth periodic extension across all four
edges and corners. Agreement holds on open neighborhoods of the seams. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

abbrev I := Fin 2
abbrev Pt := X 2

def perp (i : I) : I := if i = 0 then 1 else 0
def xy (i : I) (s r : ℝ) : Pt := fun j => if j=i then s else r

@[simp] theorem perp_zero : perp 0 = 1 := rfl
@[simp] theorem perp_one : perp 1 = 0 := rfl
@[simp] theorem perp_perp (i : I) : perp (perp i) = i := by fin_cases i <;> rfl
@[simp] theorem perp_ne (i : I) : perp i ≠ i := by fin_cases i <;> decide
@[simp] theorem ne_perp (i : I) : i ≠ perp i := (perp_ne i).symm
@[simp] theorem xy_ax (i : I) (s r : ℝ) : xy i s r i = s := by simp [xy]
@[simp] theorem xy_tr (i : I) (s r : ℝ) : xy i s r (perp i) = r := by simp [xy]
@[simp] theorem xy_get (i : I) (x : Pt) : xy i (x i) (x (perp i)) = x := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem dir_cases (i j : I) : j = i ∨ j = perp i := by
  fin_cases i <;> fin_cases j <;> decide

theorem xy_ext (i : I) {x y : Pt} (h : x i = y i) (h' : x (perp i) = y (perp i)) :
    x = y := by
  rw [← xy_get i x,← xy_get i y,h,h']

theorem xy_swap (i : I) (s r : ℝ) : xy (perp i) s r = xy i r s := by
  apply xy_ext (perp i) <;> simp [xy]

structure Size where
  n : ℕ
  many : 2 ≤ n
  a : ℝ
  pos : 0 < a
  tiny : a ≤ 1/10000

namespace Size
variable (g : Size)

def M := (g.n : ℝ)
def ρ := g.a/100
def w := 16*g.a
def b := 8*g.a+g.ρ/2
def b' := 8*g.a-g.ρ/2

theorem two : 2 ≤ g.M := by unfold M; exact_mod_cast g.many
theorem mpos : 0 < g.M := by linarith [g.two]
theorem rpos : 0 < g.ρ := div_pos g.pos (by norm_num)
theorem wpos : 0 < g.w := mul_pos (by norm_num) g.pos

def L : Lattice 2 := (LinearEquiv.smulOfNeZero ℝ Pt g.M g.mpos.ne').toContinuousLinearEquiv

@[simp] theorem L_apply (x : Pt) (i : I) : g.L x i = g.M*x i := rfl

def period (i : I) := xy i g.M 0

theorem period_eq (i : I) : g.period i = g.L (fun j => ↑((Pi.single i 1 : I → ℤ) j)) := by
  apply xy_ext i <;> simp [period]

def square (a b : ℝ) : Set Pt := Set.univ.pi fun _ => Ioo a b

theorem open_square (a b : ℝ) : IsOpen (square a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem mem_square {x : Pt} {a b : ℝ} :
    x ∈ square a b ↔ ∀ i, a < x i ∧ x i < b := by simp [square,Set.mem_pi]

theorem volume_square {a b : ℝ} (h : a ≤ b) : volume.real (square a b) = (b-a)^2 := by
  rw [measureReal_def,square,Real.volume_pi_Ioo]
  simp only [Fin.prod_univ_two,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h),sq]

theorem openPeriod_eq : openPeriod g.L = square 0 g.M := by
  ext x
  rw [mem_square]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    have ht := mem_openCube.mp hy i
    exact ⟨mul_pos g.mpos ht.1,mul_lt_of_lt_one_right g.mpos ht.2⟩
  · intro h
    refine ⟨fun i => x i/g.M,mem_openCube.mpr (fun i => ?_),?_⟩
    · exact ⟨div_pos (h i).1 g.mpos,(div_lt_one g.mpos).mpr (h i).2⟩
    · funext i
      rw [L_apply,mul_div_cancel₀ _ g.mpos.ne']

theorem shifted_eq (t : ℝ) : shifted g.L (fun _ => t) = square t (g.M+t) := by
  ext x
  change x-(fun _ => t) ∈ openPeriod g.L ↔ _
  rw [openPeriod_eq,mem_square,mem_square]
  exact forall_congr' fun i => by
    simp only [Pi.sub_apply]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem volume_period : volume.real (openPeriod g.L) = g.M^2 := by
  rw [openPeriod_eq,volume_square g.mpos.le,sub_zero]

def core := square g.w (g.M-g.w)

theorem open_core : IsOpen g.core := open_square _ _
theorem core_inside : g.core ⊆ openPeriod g.L := by
  rw [openPeriod_eq]
  intro x hx
  apply mem_square.mpr
  intro i
  obtain ⟨h₁,h₂⟩ := mem_square.mp hx i
  constructor <;> linarith [g.wpos]

theorem core_large {δ : ℝ} (h : 100 ≤ δ*g.M) :
    1-δ ≤ (periodMeasure g.L).real g.core := by
  have hw : g.w ≤ 1 := by unfold w; linarith [g.tiny]
  rw [periodMeasureReal_apply_of_subset g.core_inside,volume_period,core,
    volume_square (by linarith [g.two] : g.w ≤ g.M-g.w),le_div_iff₀ (pow_pos g.mpos 2)]
  nlinarith [mul_le_mul_of_nonneg_right h g.mpos.le,
    mul_le_mul_of_nonneg_right hw g.mpos.le,g.mpos]

theorem radii_small {δ : ℝ} (h : 100 ≤ δ*g.M) {J : Type} [Fintype J]
    (hc : Fintype.card J ≤ 100*g.n) {q : J → Bar 2} (hq : ∀ j, (q j).r = g.ρ) :
    (∑ j, (q j).r ^ 2) ≤ δ * volume.real (openPeriod g.L) := by
  have hu : g.ρ^2 ≤ 1 := pow_le_one₀ g.rpos.le (by unfold ρ; linarith [g.tiny])
  have hc' : (Fintype.card J:ℝ) ≤ 100*g.M := by unfold M; exact_mod_cast hc
  simp only [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume_period]
  apply le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  exact hc'.trans (by nlinarith [mul_le_mul_of_nonneg_right h g.mpos.le])

def box : Set Pt := {x | ∀ i, 0 ≤ x i ∧ x i ≤ g.M}
def outer := square (-g.a) (g.M+g.a)

theorem box_sub : g.box ⊆ g.outer := by
  intro x hx
  apply mem_square.mpr
  intro i
  constructor <;> linarith [hx i,g.pos]

theorem wrap_mem (x : Pt) : wrap g.L x ∈ g.box := by
  intro i
  rw [wrap,L_apply]
  exact ⟨mul_nonneg g.mpos.le (Int.fract_nonneg _),
    mul_le_of_le_one_right g.mpos.le (Int.fract_lt_one _).le⟩

def Joins (P : Pt → ℝ) : Prop :=
  ∀ i : I, ∀ x ∈ g.outer, ∀ y ∈ g.outer,
    y (perp i) = x (perp i) → y i = x i + g.M → P y = P x

def extend (P : Pt → ℝ) (x : Pt) := P (wrap g.L x)

theorem extend_periodic (P : Pt → ℝ) : periodic g.L (g.extend P) :=
  fun n x => congrArg P (wrap_add _ n x)

variable {g} {P : Pt → ℝ}

theorem Joins.step (hp : g.Joins P) (i : I) {x y : Pt}
    (hx : x ∈ g.outer) (hy : y ∈ g.outer) (he : y (perp i) = x (perp i))
    (k : ℤ) (hk : y i = x i + g.M * k) : P y = P x := by
  have hx' := mem_square.mp hx i
  have hy' := mem_square.mp hy i
  have hb : -(2:ℝ) < k ∧ (k:ℝ) < 2 := by
    constructor
    · apply lt_of_mul_lt_mul_left _ g.mpos.le
      linarith [g.tiny,g.two]
    · apply lt_of_mul_lt_mul_left _ g.mpos.le
      linarith [g.tiny,g.two]
  have hk' : -2 < k ∧ k < 2 := by exact_mod_cast hb
  obtain ⟨hk₁,hk₂⟩ := hk'
  interval_cases k
  · exact (hp i y hy x hx he.symm (by norm_num at hk; linarith)).symm
  · exact congrArg P (xy_ext i (by simpa using hk) he)
  · exact hp i x hx y hy he (by simpa using hk)

theorem Joins.eq (hp : g.Joins P) {x y : Pt} (hx : x ∈ g.outer) (hy : y ∈ g.outer)
    (n : I → ℤ) (h : x + g.L (fun i => ↑(n i)) = y) : P y = P x := by
  let z := xy 0 (y 0) (x 1)
  have hz : z ∈ g.outer := by
    apply mem_square.mpr
    intro i
    fin_cases i
    · exact mem_square.mp hy 0
    · exact mem_square.mp hx 1
  have hk (i : I) : y i = x i+g.M*(n i:ℝ) := congrFun h.symm i
  exact (hp.step 1 hz hy rfl _ (hk 1)).trans (hp.step 0 hx hz rfl _ (hk 0))

theorem Joins.extend_eq (hp : g.Joins P) {x : Pt} (hx : x ∈ g.outer) :
    g.extend P x = P x := by
  obtain ⟨n,hn⟩ := wrap_translate g.L x
  exact hp.eq hx (g.box_sub (g.wrap_mem x)) n hn

theorem Joins.germ (hp : g.Joins P) {x : Pt} (hx : x ∈ g.outer) :
    g.extend P =ᶠ[𝓝 x] P := by
  filter_upwards [(open_square _ _).mem_nhds hx] with y hy
  exact hp.extend_eq hy

theorem Joins.smooth (hp : g.Joins P) (hs : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (g.extend P) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n,hn⟩ := wrap_translate g.L x
  let b := g.L (fun i => ↑(n i))
  have ht : ContDiff ℝ ∞ (fun y : Pt => P (y+b)) := hs.comp (contDiff_id.add contDiff_const)
  apply ht.contDiffAt.congr_of_eventuallyEq
  have hb : x+b ∈ g.outer := hn.symm ▸ g.box_sub (g.wrap_mem x)
  have hc : Continuous (fun y : Pt => y+b) := continuous_id.add continuous_const
  filter_upwards [(hc.tendsto x).eventually ((open_square _ _).mem_nhds hb)] with z hz
  exact (g.extend_periodic P n z).symm.trans (hp.extend_eq hz)

end Size
end Milton.P9.Planar
