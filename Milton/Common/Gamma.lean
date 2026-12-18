import Milton.P14.Normal
import Milton.Common.TwoPhase
import Mathlib.Tactic.Module

/-!
The single-normal strain correction for an isotropic host. We keep the
normal unnormalized to allow exact integer directions in the finite sums.
-/

noncomputable section
namespace Milton.Bounds.Spherical
open Milton.Elastic Milton.P8 Milton.P14
open scoped InnerProductSpace

variable {d : ℕ} {n : X d} {Y : V d} {b h : ℝ}

def lengthSq (n : X d) := ∑ i, (n i)^2

theorem lengthSq_pos (hn : n ≠ 0) : 0 < lengthSq n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact (sq_pos_of_ne_zero (show n i ≠ 0 from hi)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i))

def traction (n : X d) (Y : V d) (i : Fin d) := ∑ j, Y.val (i,j) * n j

def contraction (n : X d) (Y : V d) := ∑ i, traction n Y i * n i

def normalPart (n : X d) (Y : V d) : V d :=
  (lengthSq n)⁻¹ • sym (fun i j => traction n Y i * n j)

def axialPart (n : X d) (Y : V d) : V d :=
  (contraction n Y / (lengthSq n)^2) • normalDyad n

def gamma (b h : ℝ) (n : X d) (Y : V d) : V d :=
  (2/b) • (normalPart n Y - axialPart n Y) + h⁻¹ • axialPart n Y

theorem normalPart_apply (n : X d) (Y : V d) (i j : Fin d) :
    (normalPart n Y).val (i,j) =
      (lengthSq n)⁻¹ * ((traction n Y i * n j + traction n Y j * n i) / 2) := rfl

theorem axialPart_apply (n : X d) (Y : V d) (i j : Fin d) :
    (axialPart n Y).val (i,j) =
      contraction n Y / (lengthSq n)^2 * (n i * n j) := by
  rw [← normalDyad_apply]
  rfl

theorem gamma_jump (b h : ℝ) (n : X d) (Y : V d) :
    symbol .plus n (gamma b h n Y) := by
  have hu : normalPart n Y ∈ strainJump n := by
    apply Submodule.smul_mem
    refine ⟨traction n Y, ?_⟩
    intro i j
    change (traction n Y i * n j + traction n Y j * n i) / 2 = _
    rw [mul_comm (traction n Y j)]
  have hv : axialPart n Y ∈ strainJump n :=
    Submodule.smul_mem _ _ (normalDyad_jump n)
  change gamma b h n Y ∈ strainJump n
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv))
    (Submodule.smul_mem _ _ hv)

theorem trace_normalPart (n : X d) (Y : V d) :
    trace (normalPart n Y) = contraction n Y / lengthSq n := by
  simp only [trace, normalPart_apply, add_self_div_two, ← Finset.mul_sum]
  rw [contraction, div_eq_mul_inv, mul_comm]

theorem trace_axialPart (hn : n ≠ 0) (Y : V d) :
    trace (axialPart n Y) = contraction n Y / lengthSq n := by
  have hl := (lengthSq_pos hn).ne'
  have he : trace (normalDyad n) = lengthSq n := by simp [trace,lengthSq,sq]
  rw [← eye_inner, axialPart, tensor_inner_smul_right, eye_inner, he]
  field_simp

theorem traction_eye (n : X d) (i : Fin d) : traction n (eye d) i = n i := by
  simp [traction, ite_mul]

theorem traction_smul (n : X d) (r : ℝ) (F : V d) (i : Fin d) :
    traction n (r • F) i = r * traction n F i := by
  change (∑ j, r * F.val (i,j) * n j) = _
  simp only [traction, mul_assoc, Finset.mul_sum]

theorem traction_add (n : X d) (F G : V d) (i : Fin d) :
    traction n (F+G) i = traction n F i + traction n G i := by
  change (∑ j, (F.val (i,j) + G.val (i,j)) * n j) = _
  simp only [traction, add_mul, Finset.sum_add_distrib]

theorem traction_sub (n : X d) (F G : V d) (i : Fin d) :
    traction n (F-G) i = traction n F i - traction n G i := by
  change (∑ j, (F.val (i,j) - G.val (i,j)) * n j) = _
  simp only [traction, sub_mul, Finset.sum_sub_distrib]

theorem traction_axialPart (hn : n ≠ 0) (Y : V d) (i : Fin d) :
    traction n (axialPart n Y) i = contraction n Y / lengthSq n * n i := by
  have hl := (lengthSq_pos hn).ne'
  have he : traction n (normalDyad n) i = n i * lengthSq n := by
    simp only [traction,normalDyad_apply,mul_assoc,lengthSq,sq,Finset.mul_sum]
  rw [axialPart, traction_smul, he]
  field_simp

theorem traction_normalPart (hn : n ≠ 0) (Y : V d) (i : Fin d) :
    traction n (normalPart n Y) i =
      (traction n Y i + contraction n Y / lengthSq n * n i) / 2 := by
  have hl := (lengthSq_pos hn).ne'
  calc
    _ = (lengthSq n)⁻¹ *
        ∑ j, (traction n Y i * (n j)^2 + n i * (traction n Y j * n j)) / 2 := by
      rw [traction, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normalPart_apply]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (lengthSq n)⁻¹ * ((traction n Y i * lengthSq n + n i * contraction n Y) / 2) = _
      field_simp

theorem trace_gamma (hn : n ≠ 0) (b h : ℝ) (Y : V d) :
    trace (gamma b h n Y) = h⁻¹ * (contraction n Y / lengthSq n) := by
  rw [← eye_inner, gamma, inner_add_right, tensor_inner_smul_right, inner_sub_right,
    tensor_inner_smul_right, eye_inner, eye_inner,
    trace_normalPart, trace_axialPart hn, sub_self, mul_zero, zero_add]

theorem gamma_stress {B : Tensor d} (hb : 0 < b) (hh : 0 < h)
    (hB : ∀ F, B F = b • F + ((h-b)*trace F) • eye d) (hn : n ≠ 0) (Y : V d) :
    symbol .minus n (Y - B (gamma b h n Y)) := by
  intro i
  change traction n (Y - B (gamma b h n Y)) i = 0
  rw [traction_sub, hB, traction_add, traction_smul, traction_smul, traction_eye, trace_gamma hn]
  rw [gamma, traction_add, traction_smul, traction_sub, traction_smul, traction_normalPart hn,
    traction_axialPart hn]
  field_simp
  ring

theorem iso_as_host (hd : 0 < d) (κ μ : ℝ) (F : V d) :
    iso d κ μ F = (2*μ) • F + ((κ + bulkShift d μ - 2*μ)*trace F) • eye d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have he : κ - 2*μ/d = κ + bulkShift d μ - 2*μ := by
    rw [bulkShift]
    field_simp
    ring
  rw [iso_apply, he]

end Milton.Bounds.Spherical
