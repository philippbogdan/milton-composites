import Milton.P9.PlanarSinglePotential

/-!
# Uniform estimates for the single-stress potential

On a collar the only apparently unbounded terms are multiplied by
the slope perturbation, of order M⁻². Writing them as products of
the rescaled coordinates gives the same bound at every period.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.Bounds Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {g : Size} {S : V 2} {B : ℝ}

def debt (S : V 2) (β : Bool) := if β then 0 else step S

theorem side_formula (ha : Allowed g S B) (i : I) (β : Bool) (x : Pt) :
    side g S i β x =
    weight g S i β * correction (lane g) (path g S i β x) +
    ((weight g S i β * slope g S i β * slope g S i β - p S (perp i))*(1/2))*
      (x i*x i) -
    debt S β * ((1/2)*(g.M⁻¹*x (perp i)) + g.M⁻¹*x i) * (g.M⁻¹*x (perp i)) := by
  have hw : jump g S β = debt S β * (g.M⁻¹*g.M⁻¹) := by
    cases β <;> simp [jump,debt,η,div_eq_mul_inv,pow_two]
  have h := pivot_slope ha i β
  rw [side,through,stairs,quad_eq S i]
  change _ - (p S i / 2 * _ + p S (perp i)/2 * _ - t S*x i*x (perp i)) = _
  unfold path transverse weight at *
  rw [hw] at h ⊢
  linear_combination -(x i*x (perp i))*h

namespace Estimate

variable (s : Size) (S : V 2) (i : I)
local notation "Xₛ" => Sample.x (s := s) (i := i)

theorem inverse : Limited (fun j : Sample s i => j.g.M⁻¹) := by
  apply Limited.of_bound (B := 1)
  intro j
  rw [abs_of_pos (inv_pos.mpr j.g.mpos)]
  exact inv_le_one_of_one_le₀ (by linarith [j.g.two])

theorem trans : Controlled Xₛ (fun j y => j.g.M⁻¹ * y (perp i)) := by
  apply Controlled.weighted (inverse s i)
  apply Limited.of_bound (B := 1)
  intro j
  rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr j.g.mpos).le j.trans.1)]
  exact (mul_le_mul_of_nonneg_left j.trans.2 (inv_pos.mpr j.g.mpos).le).trans_eq
    (inv_mul_cancel₀ j.g.mpos.ne')

theorem mass (hS : Good S) (β : Bool) : Limited (fun j : Sample s i => weight j.g S i β) := by
  have he : Limited (fun j : Sample s i => η j.g S) := by
    apply Limited.of_bound (B := step S)
    intro j
    rw [abs_of_pos (hS.eta_pos j.g)]
    exact hS.eta_le j.g
  cases β
  · exact (Limited.const _).sub he
  · exact Limited.const _

theorem corr (hS : Good S) (β : Bool) :
    Controlled Xₛ (fun j y => correction (lane j.g) (path j.g S i β y)) := by
  have hd := Limited.of_bound (B := sizeBound S)
    (fun j : Sample s i => hS.slopes j.g i β)
  exact (Controlled.ridge (X := Xₛ) (lane_ok s) i hd).cong
    (fun j y => by simp only [path,lane,Size.ρ,j.a])

theorem face (hS : Good S) (hs : 20*sizeBound S*s.a ≤ 1/100) (β : Bool) :
    Controlled Xₛ (fun j => side j.g S i β) := by
  have hd := Limited.of_bound (B := sizeBound S)
    (fun j : Sample s i => hS.slopes j.g i β)
  have hx := Sample.axial_bound s i
  have hw := mass s S i hS β
  have hc := (((hw.mul hd).mul hd).sub (Limited.const (p S (perp i)))).mul (Limited.const (1/2))
  have ht := trans s i
  have hr := ((Controlled.const Xₛ (1/2)).mul ht).add (((inverse s i).on Xₛ).mul hx)
  apply ((((hw.on Xₛ).mul (corr s S i hS β)).add ((hc.on Xₛ).mul (hx.mul hx))).sub
    (((Controlled.const Xₛ (debt S β)).mul hr).mul ht)).cong
  intro j y
  exact side_formula (hS.allowed j.g (by rw [j.a]; exact hs)) i β y

theorem vertex : Controlled Xₛ (fun j => Z j.g S) := by
  obtain ⟨A,hA,h⟩ := Z_bound s S
  refine ⟨A,hA,fun j => ?_⟩
  rcases le_or_gt (j.x (perp i)) (1/8) with h₀|h₀
  · apply h j.g j.a
    intro k
    rcases dir_cases i k with rfl|rfl
    · exact j.axial.trans (by unfold Size.w; linarith [j.g.tiny])
    · rwa [abs_of_nonneg j.trans.1]
  · apply (Jet.constant hA (v := 0) (by rw [abs_zero]; linarith) j.x).congr (sm_Z _ _)
    have hh : 4*j.g.a < j.x (perp i) := by linarith [j.g.tiny]
    filter_upwards [((continuous_apply (perp i)).tendsto j.x).eventually
      (lt_mem_nhds hh)] with x hx
    exact Z_high _ _ _ _ hx.le

theorem switching : Controlled Xₛ (fun j y => C j.g (y i)) := by
  have hh := Scalar.tails (sm_C s) (l := 3*s.a) (r := 4*s.a) (v := 1)
    (fun _ => C_zero s) (fun _ => C_one s) (by norm_num)
  exact (Controlled.shift (X := Xₛ) hh i (fun _ => 0) (fun _ => Set.mem_univ _)).cong
    (fun j y => by simp only [C,j.a,sub_zero])

theorem last : Controlled Xₛ (fun j => endFix j.g S i) := by
  apply (Controlled.const Xₛ 0).localize (fun _ => sm_fix ..)
  intro j
  have hh : j.x (perp i) < j.g.M + j.g.a/2 := by linarith [j.trans.2,j.g.pos]
  filter_upwards [((continuous_apply (perp i)).tendsto j.x).eventually
    (gt_mem_nhds hh)] with x hx
  exact end_zero _ _ _ _ hx.le

theorem chart_bound (hS : Good S) (hs : 20*sizeBound S*s.a ≤ 1/100) :
    Controlled Xₛ (fun j => chart j.g S i) := by
  have hc := switching s i
  have hf := face s S i hS hs
  exact (((((Controlled.const Xₛ 1).sub hc).mul (hf false)).add
    (hc.mul (hf true))).add (vertex s S i)).add (last s S i)

end Estimate

def response (g : Size) (S : V 2) := g.field S (chart g S)

theorem bound (s : Size) (hS : Good S) (hs : 20*sizeBound S*s.a ≤ 1/100) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : Size, g.a = s.a → ∀ x, ‖response g S x‖ ≤ A := by
  obtain ⟨D,hD,hd⟩ := Sample.chart_bound s (G := fun g _ => chart g S)
    (Estimate.chart_bound s S · hS hs)
  obtain ⟨C,hC,h⟩ := Size.uniform_paste s hD
  refine ⟨‖S‖+2*C,by linarith [norm_nonneg S],fun g hg x => ?_⟩
  have ha := hS.allowed g (by rw [hg]; exact hs)
  have hc := corners ha
  have he := h g hg (chart g S) (sm_chart g S) (hd g hg 0 (by simp))
  obtain ⟨n,hn⟩ := Milton.P8.wrap_translate g.L x
  rw [response,← hc.per (sm_chart g S) S n x,hn,Size.field,
    airy_local (hc.joins.germ (g.box_sub (g.wrap_mem x)))]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (he _ (g.wrap_mem x)).norm_airy)

end Milton.P9.Planar.Single
