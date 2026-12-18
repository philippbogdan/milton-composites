import Milton.P9.PlanarPotential

/-!
# A bound independent of the period

The staircases are quadratic plus bounded periodic remainders. Subtract
the prescribed quadratic before estimating the derivatives. The terms
growing with the transverse coordinate all carry a factor of η.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Set Filter Topology
open scoped ContDiff

theorem Limited.congr {D : Type} {u v : D → ℝ} (h : Limited u) (he : ∀ j, v j = u j) :
    Limited v := by rwa [show v = u from funext he]

structure Sample (s : Size) (i : I) where
  g : Size
  a : g.a = s.a
  T : V 2
  small : ‖T‖ ≤ 1
  x : Pt
  axial : |x i| ≤ g.w
  trans : x (perp i) ∈ Icc 0 g.M

namespace Sample
variable (s : Size) (i : I)

theorem component (u v : I) : Limited (fun j : Sample s i => j.T.val (u,v)) := by
  apply Limited.of_bound (B := 1)
  intro j
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le j.T.val (u,v)).trans j.small

theorem axial_bound : Controlled (x (s := s) (i := i)) (fun _ y => y i) := by
  apply Controlled.coord
  apply Limited.of_bound (B := 1)
  intro j
  refine j.axial.trans ?_
  unfold Size.w
  linarith [j.g.tiny]

theorem chart_bound {G : Size → V 2 → Size.Chart}
    (h : ∀ i, Controlled (x (s := s) (i := i)) (fun j => G j.g j.T i)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Size), g.a = s.a → ∀ T : V 2, ‖T‖ ≤ 1 →
      g.ChartBound (G g T) B := by
  obtain ⟨A,ha,h₀⟩ := h 0
  obtain ⟨B,hb,h₁⟩ := h 1
  refine ⟨max A B,ha.trans (le_max_left _ _),fun g hg T hT k y hy hr => ?_⟩
  fin_cases k
  · exact (h₀ ⟨g,hg,T,hT,y,hy,hr⟩).mono (le_max_left _ _)
  · exact (h₁ ⟨g,hg,T,hT,y,hy,hr⟩).mono (le_max_right _ _)

end Sample

namespace Diag.Potential
variable (g : Size) (e : Pt) (T : V 2)

def cost (i : I) (β : Bool) :=
  (load g e T i false * slope g e i false β * slope g e i false β +
   load g e T i true * slope g e i true β * slope g e i true β -
   p T (perp i)) * (1/2)

theorem side_formula (i : I) (β : Bool) (x : Pt) :
    side g e T i β x =
      load g e T i false * correction (lane g false) (path g e i false β x) +
      load g e T i true * correction (lane g true) (path g e i true β x) -
      fixup g e T i β * adjust g (path g e i true β x - g.M) +
      cost g e T i β * (x i * x i) +
      ((if β then 0 else e i) * p T i) * x i * (η g * x (perp i)) := by
  rw [side,via,quad_eq T i,stairs,stairs]
  have h₁ := load_sum g e T i
  have h₂ := load_slope g e T i β
  simp only [cost,path,transverse,p,shear,lag] at h₁ h₂ ⊢
  cases β <;> simp only [Bool.false_eq_true,↓reduceIte] at h₂ ⊢ <;>
    linear_combination (x (perp i)^2/2) * h₁ - (x i * x (perp i)) * h₂

variable {g e T} (s : Size) (i : I)

theorem profile_eq {g s : Size} (h : g.a = s.a) :
    (∀ σ, lane g σ = lane s σ) ∧ adjust g = adjust s ∧
    hinge g = hinge s ∧ blend g = blend s ∧ remnant g = remnant s := by
  simp [lane,adjust,hinge,Size.ρ,cross,h]
  constructor <;> funext t <;> simp [blend,remnant,hinge,Size.ρ,cross,h]

theorem etab : Limited (fun j : Sample s i => η j.g) :=
  Limited.of_bound fun j => by rw [abs_of_pos (eta_pos _)]; exact eta_le _

theorem transverseb : Controlled (Sample.x (s := s) (i := i))
    (fun j y => η j.g * y (perp i)) := by
  apply Controlled.weighted (etab s i)
  apply Limited.of_bound (B := 1)
  intro j
  rw [abs_of_nonneg (mul_nonneg (eta_pos _).le j.trans.1)]
  exact (mul_le_mul_of_nonneg_left j.trans.2 (eta_pos _).le).trans (eta_mul _)

variable (e)

theorem momentb : Limited (fun j : Sample s i => moment j.g e j.T) := by
  have h : Limited (fun j : Sample s i => η j.g * j.g.M) :=
    Limited.of_bound fun j => by rw [abs_of_pos (mul_pos (eta_pos _) j.g.mpos)]; exact eta_mul _
  apply ((h.mul (Limited.const (e 0))).mul (Sample.component s i 0 0)).congr
  intro j
  unfold moment lag p
  ring

theorem fixupb (β : Bool) : Limited (fun j : Sample s i => fixup j.g e j.T i β) := by
  unfold fixup
  by_cases h : i = 0 ∧ β = false
  · simp only [h]
    exact momentb e s i
  · simp only [h,↓reduceIte]
    exact Limited.const _

theorem slopeb (σ β : Bool) : Limited (fun j : Sample s i => slope j.g e i σ β) := by
  cases β
  · exact Limited.const _
  · exact (Limited.const _).add ((etab s i).mul (Limited.const _))

theorem loadb (σ : Bool) : Limited (fun j : Sample s i => load j.g e j.T i σ) := by
  have hp := Sample.component s i i i
  have ht := Sample.component s i 0 1
  have hh := (etab s i).mul (Limited.const (e i))
  apply ((hp.add ((Limited.const (sgn σ)).mul (ht.sub (hh.mul hp)))).mul
    (Limited.const (1/2))).congr
  intro j
  unfold load p lag shear
  ring

theorem costb (β : Bool) : Limited (fun j : Sample s i => cost j.g e j.T i β) := by
  have h σ := ((loadb e s i σ).mul (slopeb e s i σ β)).mul (slopeb e s i σ β)
  exact (((h false).add (h true)).sub (Sample.component s i (perp i) (perp i))).mul
    (Limited.const _)

theorem corrb (σ β : Bool) : Controlled (Sample.x (s := s) (i := i))
    (fun j y => correction (lane j.g σ) (path j.g e i σ β y)) := by
  apply (Controlled.ridge (lane_ok s σ) i (slopeb e s i σ β)).cong
  intro j y
  rw [(profile_eq j.a).1]
  rfl

theorem adjustb (he : ∀ i, |e i| ≤ 1) (β : Bool) :
    Controlled (Sample.x (s := s) (i := i))
      (fun j y => adjust j.g (path j.g e i true β y - j.g.M)) := by
  have arg (j : Sample s i) (y : Pt) :
      linearArg i (-slope j.g e i true β) 1 (-j.g.M) y =
        path j.g e i true β y - j.g.M := by
    unfold linearArg path transverse
    ring
  have h := Controlled.scalar (X := Sample.x) (adjust_scalar s) i (slopeb e s i true β).neg
    (Limited.const 1) (fun j => -j.g.M) (fun j => by
      rw [arg,mem_Iic]
      linarith [(abs_le.mp (path_add j.g he i true β j.axial)).2,j.trans.2])
  apply h.cong
  intro j y
  rw [arg,(profile_eq j.a).2.1]

theorem sideb (he : ∀ i, |e i| ≤ 1) (β : Bool) :
    Controlled (Sample.x (s := s) (i := i)) (fun j => side j.g e j.T i β) := by
  let x := Sample.x (s := s) (i := i)
  have h σ := ((loadb e s i σ).on x).mul (corrb e s i σ β)
  have ha := ((fixupb e s i β).on x).mul (adjustb e s i he β)
  have hc := ((costb e s i β).on x).mul
    ((Sample.axial_bound s i).mul (Sample.axial_bound s i))
  have hp := (Limited.const (if β then 0 else e i)).mul (Sample.component s i i i)
  have hl := ((hp.on x).mul (Sample.axial_bound s i)).mul (transverseb s i)
  exact (((((h false).add (h true)).sub ha).add hc).add hl).cong
    (fun _ _ => side_formula _ _ _ _ _ _)

theorem blendb (k : I) (c : Sample s i → ℝ) :
    Controlled (Sample.x (s := s) (i := i)) (fun j y => blend j.g (y k - c j)) := by
  apply (Controlled.shift (blend_scalar s) k c (fun _ => mem_univ _)).cong
  intro j y
  rw [(profile_eq j.a).2.2.2.1]

theorem blendb' (k : I) :
    Controlled (Sample.x (s := s) (i := i)) (fun j y => blend j.g (y k)) :=
  (blendb s i k (fun _ => 0)).cong (fun _ _ => by rw [sub_zero])

theorem remnantb (k : I) (hk : ∀ j : Sample s i, -1 ≤ j.x k) :
    Controlled (Sample.x (s := s) (i := i)) (fun j y => remnant j.g (y k)) := by
  have h := Scalar.right (remnant_smooth s) (fun _ h => remnant_high s h) (-1)
  apply (Controlled.shift (X := Sample.x (s := s) (i := i)) h k (fun _ => 0)
    (fun j => by rw [sub_zero]; exact hk j)).cong
  intro j y
  rw [(profile_eq j.a).2.2.2.2,sub_zero]

theorem hingeb :
    Controlled (Sample.x (s := s) (i := i)) (fun j y => hinge j.g (y (perp i) - j.g.M)) := by
  apply (Controlled.shift (X := Sample.x (s := s) (i := i)) (hinge_scalar s)
    (perp i) (fun j => j.g.M) (fun j => sub_nonpos.mpr j.trans.2)).cong
  intro j y
  rw [(profile_eq j.a).2.2.1]

theorem extrab :
    Controlled (Sample.x (s := s) (i := i)) (fun j => extra j.g e j.T i) := by
  let x := Sample.x (s := s) (i := i)
  have hm := (momentb e s i).on x
  have h₁ := Controlled.const x 1
  by_cases h : i = 0
  · have hr := remnantb s i (perp i) (fun j => by linarith [j.trans.1])
    exact ((hm.mul (h₁.sub (blendb' s i i))).mul ((hingeb s i).sub hr)).cong
      fun _ _ => ite_eq_left h
  · have hr := remnantb s i i (fun j => by
      have hh := (abs_le.mp j.axial).1
      unfold Size.w at hh
      linarith [j.g.tiny])
    exact ((hm.mul hr).mul ((blendb s i (perp i) (fun j => j.g.M)).sub
      (h₁.sub (blendb' s i (perp i))))).cong fun _ _ => ite_eq_right h

theorem chartb (he : ∀ i, |e i| ≤ 1) :
    Controlled (Sample.x (s := s) (i := i)) (fun j => chart j.g e j.T i) := by
  have hb := blendb' s i i
  have hl := ((Controlled.const Sample.x 1).sub hb).mul (sideb e s i he false)
  exact (hl.add (hb.mul (sideb e s i he true))).add (extrab e s i)

theorem bound (he : ∀ i, |e i| ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g : Size, g.a = s.a →
      ∀ T : V 2, ‖T‖ ≤ 1 → g.Corners (chart g e T) (vertex g e T) →
      ∀ x, ‖g.field T (chart g e T) x‖ ≤ B := by
  obtain ⟨A,hA,h⟩ := Sample.chart_bound s (G := fun g T => chart g e T)
    (fun i => chartb e s i he)
  obtain ⟨B,hB,hb⟩ := Size.uniform_field s hA
  exact ⟨B,hB,fun g hg T ht hc => hb _ hg _ _ _ ht (chart_smooth _ _ _) (h _ hg _ ht) hc⟩

end Diag.Potential
end Milton.P9.Planar
