import Milton.P1.Cost
import Milton.Common.SquareModes

/-!
On the four rectangles the first pair of columns uses the exact row and
column averages. For the rotated flux it is enough to approximate the
active entries. The passive entries will be paid for after fixing this
approximation.
-/
noncomputable section
namespace Milton.P1
open MeasureTheory Filter Topology Milton.Transport Milton.Planar Milton.Square
open scoped InnerProductSpace Milton.Transport Classical

def primalTrial : Field 2 2 :=
  ![(-t*b) • (fun j => if j = (0 : Fin 2) then A else 0),
    (-t*a) • (fun j => if j = (1 : Fin 2) then B else 0)]

theorem primal_compatible : Compatible primalTrial := by
  intro j
  fin_cases j
  · refine (G 2).smul_mem (-t*b) (axis_gradient 0 A ?_)
    rintro l c (⟨i,hi,hk⟩|hk)
    · fin_cases i
      · exact (hi rfl).elim
      · exact A_mode l c (.inl hk)
    · exact A_mode l c (.inr hk)
  · refine (G 2).smul_mem (-t*a) (axis_gradient 1 B ?_)
    rintro l c (⟨i,hi,hk⟩|hk)
    · fin_cases i
      · exact B_mode l c (.inl hk)
      · exact (hi rfl).elim
    · exact B_mode l c (.inr hk)

theorem primal_ae : ∀ᵐ x : T 2,
    total u primalTrial x = active (a - t*b*A x) (b - t*a*B x) := by
  filter_upwards [Lp.coeFn_smul (-t*b) A, Lp.coeFn_smul (-t*a) B,
    Lp.coeFn_zero ℝ 2 (volume : Measure (T 2))] with x ha hb hz
  funext j i
  fin_cases j <;> fin_cases i
  · change a + ((-t*b) • A : H 2) x = _
    rw [ha]
    simp [active]
    ring
  · change 0 + ((-t*b) • (0 : H 2)) x = 0
    rw [smul_zero, hz]
    simp
  · change 0 + ((-t*a) • (0 : H 2)) x = 0
    rw [smul_zero, hz]
    simp
  · change b + ((-t*a) • B : H 2) x = _
    rw [hb]
    simp [active]
    ring

def correction (X : H 2) : H 2 :=
  (-t/2) • (chi - Lp.const 2 volume f₀ - X)

def ideal (X : H 2) : H 2 := atP (correction X)

theorem ideal_ae (X : H 2) :
    ∀ᵐ x : T 2, ideal X x = (1 - t*(chi x - X x))/2 := by
  filter_upwards [coe_atP (correction X),
    Lp.coeFn_smul (-t/2) (chi - Lp.const 2 volume f₀ - X),
    Lp.coeFn_sub (chi - Lp.const 2 volume f₀) X, Lp.coeFn_sub chi (Lp.const 2 volume f₀),
    Lp.coeFn_const 2 (volume : Measure (T 2)) f₀] with x h₁ h₂ h₃ h₄ h₅
  rw [ideal, h₁, correction, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, Pi.sub_apply, h₅]
  simp only [Function.const_apply,smul_eq_mul,p]
  ring

theorem approximate_dual :
    ∃ g : ℕ → Field 2 2, (∀ n, Compatible (g n)) ∧
      Tendsto (fun n => activeIntegral square (atP (g n 0 1)) (atP (g n 1 0)))
        atTop (𝓝 (activeIntegral square (ideal A) (ideal B))) := by
  obtain ⟨e,he,hA⟩ := approximate_component 1 (correction A) (by
    intro l c h
    rw [correction, real_inner_smul_left, f₀, chi_sub_A_mode l c h, mul_zero])
  obtain ⟨f,hf,hB⟩ := approximate_component 0 (correction B) (by
    intro l c h
    rw [correction, real_inner_smul_left, f₀, chi_sub_B_mode l c h, mul_zero])
  refine ⟨fun n => ![e n, f n], ?_, ?_⟩
  · intro n j
    fin_cases j
    · exact he n
    · exact hf n
  · exact activeIntegral_tendsto measurable_s
      (tendsto_const_nhds.add hA) (tendsto_const_nhds.add hB)

def average4 (C : ℝ → ℝ → ℝ) : ℝ :=
  (12*C 0 0 + 8*C 1 0 + 3*C 0 1 + 2*C 1 1)/25

theorem four_tiles (f : T 2 → ℝ) (C : ℝ → ℝ → ℝ)
    (h : ∀ᵐ x : T 2, f x = C (U x) (W x)) : (∫ x : T 2, f x) = average4 C := by
  let z := C 0 0
  let a := C 1 0 - z
  let b := C 0 1 - z
  let d := C 1 1 - C 1 0 - C 0 1 + z
  have he : ∀ᵐ x : T 2, f x = z + a*U x + b*W x + d*(U x * W x) := by
    filter_upwards [h, Square.ae] with x hf hx
    rcases hx with ⟨hu,hw,-⟩
    rcases hu with hu | hu <;> rcases hw with hw | hw <;>
      rw [hf,hu,hw] <;> unfold d a b z <;> ring
  have hu := (Lp.memLp U).integrable (by norm_num)
  have hw := (Lp.memLp W).integrable (by norm_num)
  have hp := int_prod (Lp.memLp U) (Lp.memLp W)
  have h₀ : Integrable (fun x : T 2 => z + a*U x) :=
    (integrable_const z).add (hu.const_mul a)
  have h₁ : Integrable (fun x : T 2 => z + a*U x + b*W x) := h₀.add (hw.const_mul b)
  rw [integral_congr_ae he, integral_add h₁ (hp.const_mul d),
    integral_add h₀ (hw.const_mul b), integral_add (integrable_const z) (hu.const_mul a),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_U, integral_W, integral_UW]
  simp [average4,d,a,b,z]
  ring

/-- The ideal cost depends only on the two strip indicators. -/
def tile (u w : ℝ) : ℝ :=
  let c := u + w - 2*u*w
  let A₀ := 3/5 * (u - 2/5)
  let B₀ := 1/5 * (w - 1/5)
  let x := a - t*b*A₀
  let y := b - t*a*B₀
  (x^2 + y^2 + 2*(t*c)*x*y) +
    activeDual (t*c) ((1 - t*(c - A₀))/2) ((1 - t*(c - B₀))/2)

theorem phase_active (M : ℝ) (i : Bool) (x y : ℝ) :
    phase M i (active x y) = x^2 + y^2 + 2*tau i*x*y := by
  cases i <;> simp [phase,active,tau]

theorem tag_square (x : T 2) : tau (tag square x) = t * (if x ∈ s then 1 else 0) := by
  by_cases hx : x ∈ square <;> simp [tag, tau, s, hx]

theorem ideal_cost (M : ℝ) :
    energy square (phase M) u primalTrial + activeIntegral square (ideal A) (ideal B) =
    average4 tile := by
  have he := int_selected_phase measurable_s M (total_L2 u primalTrial)
  have hd := int_active_tags measurable_s (ideal A) (ideal B)
  refine (integral_add he hd).symm.trans ?_
  apply four_tiles
  filter_upwards [primal_ae, ideal_ae A, ideal_ae B, Square.ae] with x h₁ h₂ h₃ h₄
  obtain ⟨-, -, ha, hb, hc, heq⟩ := h₄
  change phase M (tag square x) (total u primalTrial x) +
    activeDual (tau (tag square x)) (ideal A x) (ideal B x) = _
  rw [h₁,phase_active,h₂,h₃,tag_square,← heq,ha,hb,hc]
  rfl

set_option maxHeartbeats 800000 in
theorem numerical_cost :
    average4 tile + k*f₀ < 2*omega v rotated + (c₀ + 1/10^7*t^3) := by
  norm_num [average4,tile,activeDual,a,b,t,k,f₀,omega,v,rotated,active,c₀]

/-- First fix the active approximation, then increase the anisotropy.
One pair of compatible trials works for all sufficiently large M. -/
theorem finite_trial :
    ∃ h : Field 2 2, Compatible h ∧ ∀ᶠ M : ℝ in atTop,
      energy square (phase M) u primalTrial + energy square (dual M) rotated h + k*f₀ <
        2*omega v rotated + (c₀ + 1/10^7*t^3) := by
  obtain ⟨g,hg,hlim⟩ := approximate_dual
  have ha := (ideal_cost 1).symm
  have h₁ := numerical_cost
  rw [ha] at h₁
  have h₂ := ((tendsto_const_nhds (x := energy square (phase 1) u primalTrial)).add hlim).add
    (tendsto_const_nhds (x := k*f₀))
  obtain ⟨n,hn⟩ := (h₂.eventually (gt_mem_nhds h₁)).exists
  refine ⟨g n,hg n,?_⟩
  have h₃ := ((tendsto_const_nhds (x := energy square (phase 1) u primalTrial)).add
    (energy_dual_tendsto measurable_s (g n))).add (tendsto_const_nhds (x := k*f₀))
  filter_upwards [h₃.eventually (gt_mem_nhds hn)] with M hM
  have he : energy square (phase M) u primalTrial = energy square (phase 1) u primalTrial :=
    add_right_cancel ((ideal_cost M).trans ha)
  rw [he]
  exact hM

end Milton.P1
