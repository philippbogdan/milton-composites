import Milton.P9.Hub
import Milton.P9.Windows

/-!
# Directions of the straight portions

Normalization divides by the axial component. All upper components
are nonzero, so a common bound on slopes and amplitudes works on
a neighborhood of zero perturbation. Arbitrarily close alignment of
the two portions may be required after the period is chosen.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Filter Topology
variable {d : ℕ} {κ : Type} {R : Submodule ℝ (V d)} {S : V d}

theorem finite_major [Fintype κ] (f : κ → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k, f k < B := by
  let s := ∑ k, |f k|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨s+1,le_add_of_nonneg_left hs,fun k => ?_⟩
  have ht : |f k| ≤ s := Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  exact ((le_abs_self _).trans ht).trans_lt (lt_add_of_pos_right _ zero_lt_one)

namespace Axis

def direction (i : Fin d) (x : X d) : X d := (x i)⁻¹ • x
def amplitude (i : Fin d) (x : X d) : ℝ := x i / 2

theorem normal {i : Fin d} {x : X d} (h : x i ≠ 0) : direction i x i = 1 := by
  rw [direction,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ h]

theorem force {i : Fin d} {x : X d} (h : x i ≠ 0) :
    (2 * amplitude i x) • direction i x = x := by
  rw [amplitude,mul_div_cancel₀ _ two_ne_zero,direction,smul_inv_smul₀ h]

theorem transverse {i : Fin d} {x v : X d} (h : v ⬝ᵥ x = 0) :
    v ⬝ᵥ direction i x = 0 := by
  rw [direction,dotProduct_smul,h,smul_zero]

structure Good (B : ℝ) (i : Fin d) (x : X d) : Prop where
  ne : x i ≠ 0
  slope : ‖direction i x‖ ≤ B
  size : |amplitude i x| ≤ B

theorem near {i : Fin d} {x y : X d} (hx : x i ≠ 0)
    {B : ℝ} (hs : ‖direction i x‖ < B) (ha : |amplitude i x| < B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ η : ℝ in 𝓝 0, Good B i (x - η • y) ∧
      ‖direction i (x - η • y) - direction i x‖ ≤ ε ∧
      |amplitude i (x - η • y) - amplitude i x| ≤ ε := by
  let f := fun η : ℝ => x - η • y
  have ht : Tendsto f (𝓝 0) (𝓝 x) := by
    have hc : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
    simpa [f] using hc.tendsto 0
  have hc := (continuous_apply i).continuousAt.tendsto.comp ht
  have hr : Tendsto (fun η => direction i (f η)) (𝓝 0) (𝓝 (direction i x)) :=
    (hc.inv₀ hx).smul ht
  have hm : Tendsto (fun η => amplitude i (f η)) (𝓝 0) (𝓝 (amplitude i x)) := hc.div_const 2
  have hd : ∀ᶠ η in 𝓝 (0:ℝ), ‖direction i (f η) - direction i x‖ < ε := by
    refine (hr.sub_const (direction i x)).norm.eventually (p := fun y => y < ε) ?_
    simp only [sub_self,norm_zero]
    exact gt_mem_nhds hε
  have hd' : ∀ᶠ η in 𝓝 (0:ℝ), |amplitude i (f η) - amplitude i x| < ε := by
    refine (hm.sub_const (amplitude i x)).abs.eventually (p := fun y => y < ε) ?_
    simp only [sub_self,abs_zero]
    exact gt_mem_nhds hε
  filter_upwards [hc.eventually (eventually_ne_nhds hx),
    hr.norm.eventually (gt_mem_nhds hs),hm.abs.eventually (gt_mem_nhds ha),hd,hd']
    with η h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₁,h₂.le,h₃.le⟩,h₄.le,h₅.le⟩

end Axis

open Axis

namespace Design
variable (D : Design R S) (η : ℝ) (s : Bool) (i : Fin d)

def hi : X d := column (D.upper s) i
def lo : X d := column (D.upper s - η • D.delta s) i

theorem lo_eq : D.lo η s i = D.hi s i - η • column (D.delta s) i := rfl

end Design

structure Orientation (D : Design R S) (B η : ℝ) : Prop where
  bound : 1 ≤ B
  spoke : ∀ i, ‖D.spoke i‖ ≤ B
  upper : ∀ s i, Good B i (D.hi s i)
  lower : ∀ s i, Good B i (D.lo η s i)

def Aligned (D : Design R S) (η ε : ℝ) : Prop :=
  ∀ s i, ‖direction i (D.lo η s i) - direction i (D.hi s i)‖ ≤ ε ∧
    |amplitude i (D.lo η s i) - amplitude i (D.hi s i)| ≤ ε

theorem orient_all [Fintype κ] {s : κ → V d} (D : ∀ k, Design R (s k)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k, Orientation (D k) B η ∧ Aligned (D k) η ε := by
  let f := fun t : κ × Bool × Fin d =>
    let x := (D t.1).hi t.2.1 t.2.2
    ‖(D t.1).spoke t.2.2‖ + ‖direction t.2.2 x‖ + |amplitude t.2.2 x|
  obtain ⟨B,hB,h⟩ := finite_major f
  refine ⟨B,hB,fun ε hε => ?_⟩
  have hs (k a i) : ‖(D k).spoke i‖ < B ∧
      ‖direction i ((D k).hi a i)‖ < B ∧ |amplitude i ((D k).hi a i)| < B := by
    have he := h (k,a,i)
    dsimp only [f] at he
    have h₁ := norm_nonneg ((D k).spoke i)
    have h₂ := norm_nonneg (direction i ((D k).hi a i))
    have h₃ := abs_nonneg (amplitude i ((D k).hi a i))
    exact ⟨by linarith,by linarith,by linarith⟩
  apply eventually_all.mpr
  intro k
  have hu (a i) : Good B i ((D k).hi a i) :=
    ⟨(D k).normal a i,(hs k a i).2.1.le,(hs k a i).2.2.le⟩
  have hn := eventually_all.mpr fun a => eventually_all.mpr fun i =>
    Axis.near (y := column ((D k).delta a) i) (hu a i).ne
      (hs k a i).2.1 (hs k a i).2.2 ε hε
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with η hη
  exact ⟨⟨hB,fun i => (hs k false i).1.le,hu,fun a i => (hη a i).1⟩,fun a i => (hη a i).2⟩

end Milton.P9
