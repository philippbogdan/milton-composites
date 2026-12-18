import Milton.Common.Isotropic
import Mathlib.Tactic.FinCases

/-!
A two-load variational identity. Rotations on the two trials commute
with taking infima. In a plane one physical rotation of order three
then suffices for exact isotropy.
-/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter
open scoped InnerProductSpace Topology

/-- The shear plane in physical coordinates. -/
def shear (a b : ℝ) : V 2 :=
  ⟨WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then if ij.1 = 0 then a else -a else b), by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

@[simp] theorem shear00 (a b : ℝ) : (shear a b).val (0,0) = a := rfl
@[simp] theorem shear11 (a b : ℝ) : (shear a b).val (1,1) = -a := rfl
@[simp] theorem shear01 (a b : ℝ) : (shear a b).val (0,1) = b := rfl
@[simp] theorem shear10 (a b : ℝ) : (shear a b).val (1,0) = b := rfl

@[simp] theorem trace_shear (a b : ℝ) : trace (shear a b) = 0 := by
  simp [trace, Fin.sum_univ_two]

theorem shear_inner (a b u v : ℝ) :
    ⟪shear a b, shear u v⟫_ℝ = 2 * (a*u + b*v) := by
  simp only [inner_eq_sum, Fin.sum_univ_two, shear00, shear01, shear10, shear11]
  ring

theorem plane_ext {F H : V 2} (h₀ : F.val (0,0) = H.val (0,0))
    (h₁ : F.val (0,1) = H.val (0,1)) (h₂ : F.val (1,1) = H.val (1,1)) : F = H := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₁
  · exact (F.property 1 0).trans (h₁.trans (H.property 0 1))
  · exact h₂

@[simp] theorem entry_add (F H : V 2) (i j : Fin 2) :
    (F + H).val (i,j) = F.val (i,j) + H.val (i,j) := rfl
@[simp] theorem entry_smul (a : ℝ) (F : V 2) (i j : Fin 2) :
    (a • F).val (i,j) = a * F.val (i,j) := rfl

theorem plane_decomp (F : V 2) :
    F = shear ((F.val (0,0) - F.val (1,1))/2) (F.val (0,1)) + (trace F / 2) • eye 2 := by
  apply plane_ext <;> simp [trace, Fin.sum_univ_two] <;> ring

theorem shear_combine (a b u v t s : ℝ) :
    a • shear u v + b • shear t s = shear (a*u + b*t) (a*v + b*s) := by
  apply plane_ext <;> simp
  ring

/-- Two scalar multiples of trial strains can be added on the same cell. -/
def PairBound (q : V 2 → ℝ) : Prop :=
  ∀ (a b : ℝ) (F H : V 2),
    q (a • F + b • H) + q ((-b) • F + a • H) ≤ (a^2+b^2)*(q F + q H)

namespace PairBound
variable {q : V 2 → ℝ} (hp : PairBound q)
include hp

theorem zero (hn : ∀ F, 0 ≤ q F) : q 0 = 0 := by
  have h := hp 0 0 0 0
  simp only [zero_smul, neg_zero, add_zero, sq, mul_zero, zero_mul] at h
  linarith [hn 0]

theorem smul (hn : ∀ F, 0 ≤ q F) (a : ℝ) (F : V 2) : q (a • F) = a^2 * q F := by
  have h (t : ℝ) (E : V 2) : q (t • E) ≤ t^2 * q E := by
    simpa [hp.zero hn] using hp t 0 E 0
  refine le_antisymm (h a F) ?_
  by_cases ha : a = 0
  · simp [ha, hp.zero hn]
  have k := h a⁻¹ (a • F)
  rw [inv_smul_smul₀ ha, inv_pow] at k
  simpa [mul_assoc, ha] using mul_le_mul_of_nonneg_left k (sq_nonneg a)

theorem eq (hn : ∀ F, 0 ≤ q F) (a b : ℝ) (F H : V 2) :
    q (a • F + b • H) + q ((-b) • F + a • H) = (a^2+b^2)*(q F + q H) := by
  refine le_antisymm (hp a b F H) ?_
  have h := hp a (-b) (a • F + b • H) ((-b) • F + a • H)
  have h1 : a • (a • F + b • H) + -b • (-b • F + a • H) = (a^2+b^2) • F := by
    apply plane_ext <;> simp only [entry_add, entry_smul] <;> ring
  have h2 : - -b • (a • F + b • H) + a • (-b • F + a • H) = (a^2+b^2) • H := by
    apply plane_ext <;> simp only [entry_add, entry_smul] <;> ring
  rw [h1, h2, neg_sq, hp.smul hn, hp.smul hn] at h
  rcases (show 0 ≤ a^2 + b^2 by positivity).eq_or_lt with h0|h0
  · rw [← h0, zero_mul]
    exact add_nonneg (hn _) (hn _)
  apply le_of_mul_le_mul_left _ h0
  convert h using 1
  ring

theorem parallelogram (hn : ∀ F, 0 ≤ q F) (F H : V 2) :
    q (F + H) + q (F - H) = 2 * (q F + q H) := by
  simpa [add_comm H F, sub_eq_add_neg, add_comm (-H) F, add_comm (q H) (q F),
    show (1:ℝ)+1=2 by norm_num] using hp.eq hn 1 1 H F

theorem add_null_le (hn : ∀ F, 0 ≤ q F) (F H : V 2) (hz : q H = 0) :
    q (F + H) ≤ q F := by
  have h : Tendsto (fun t : ℝ => (1+t^2)*q F) (𝓝[>] 0) (𝓝 (q F)) := by
    have hcont : Continuous (fun t : ℝ => (1+t^2)*q F) := by fun_prop
    simpa using ((hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  have h' := hp 1 t F (t⁻¹ • H)
  rw [one_smul, smul_inv_smul₀ ht', one_pow, hp.smul hn, hz, mul_zero, add_zero] at h'
  exact le_trans (le_add_of_nonneg_right (hn _)) h'

theorem add_null (hn : ∀ F, 0 ≤ q F) (F H : V 2) (hz : q H = 0) :
    q (F + H) = q F := by
  refine le_antisymm (hp.add_null_le hn F H hz) ?_
  have hnH : q (-H) = 0 := by simpa [hz] using hp.smul hn (-1) H
  simpa using hp.add_null_le hn (F + H) (-H) hnH

end PairBound


/-- Replacing a strain by its image under conjugation by the
counterclockwise rotation through 120 degrees cannot increase cost. -/
def ThirdTurn (q : V 2 → ℝ) : Prop :=
  ∀ a b, q (shear ((-a + Real.sqrt 3 * b)/2) ((-b - Real.sqrt 3 * a)/2)) ≤ q (shear a b)

namespace PairBound
variable {q : V 2 → ℝ} (hp : PairBound q) (hn : ∀ F, 0 ≤ q F) (hr : ThirdTurn q)
include hp hn hr

theorem quarter (a b : ℝ) : q (shear (-b) a) = q (shear a b) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle (x y : ℝ) : q (shear (-y) x) ≤ q (shear x y) := by
    let F := shear x y
    let G := shear (-y) x
    let r := Real.sqrt 3
    have hp' := hp.parallelogram hn ((-1/2:ℝ) • F) ((r/2) • G)
    rw [hp.smul hn, hp.smul hn, show (r/2)^2 = 3/4 by
      change (Real.sqrt 3 / 2)^2 = 3/4
      rw [div_pow, h3]
      norm_num] at hp'
    have h₁ : q ((-1/2:ℝ) • F - (r/2) • G) ≤ q F := by
      rw [sub_eq_add_neg, ← neg_smul, shear_combine]
      change _ ≤ q (shear x y)
      convert hr x y using 3 <;> dsimp [r] <;> ring
    have h₂ : q ((-1/2:ℝ) • F + (r/2) • G) ≤ q F := by
      rw [shear_combine]
      refine le_trans ?_ (hr x y)
      have h := hr ((-x + r*y)/2) ((-y-r*x)/2)
      convert h using 3 <;> dsimp [r] <;> ring_nf <;> rw [h3] <;> ring
    change q G ≤ q F
    linarith
  have hm : shear (-a) (-b) = (-1:ℝ) • shear a b := by
    apply plane_ext <;> simp
  have h := hle (-b) a
  rw [hm, hp.smul hn] at h
  exact le_antisymm (hle a b) (by linarith)

theorem radial (a b : ℝ) : q (shear a b) = (a^2+b^2)*q (shear 1 0) := by
  have hu : q (shear 0 1) = q (shear 1 0) := by simpa using hp.quarter hn hr 1 0
  have h := hp.eq hn a b (shear 1 0) (shear 0 1)
  rw [shear_combine, shear_combine, hu] at h
  simp only [mul_one, mul_zero, add_zero, zero_add, hp.quarter hn hr a b] at h
  linarith

theorem isotropic_zero (hz : q (eye 2) = 0) (F : V 2) :
    q F = quad (iso 2 0 (q (shear 1 0)/4)) F := by
  let a := (F.val (0,0) - F.val (1,1))/2
  let b := F.val (0,1)
  have hq : q F = q (shear a b) := by
    calc
      _ = q (shear a b + (trace F / 2) • eye 2) := congrArg q (plane_decomp F)
      _ = _ := hp.add_null hn _ _ (by rw [hp.smul hn, hz, mul_zero])
  rw [hq, hp.radial hn hr, (iso_isotropic 2 _ _).2]
  have hs := F.property 1 0
  rw [inner_eq_sum]
  dsimp [a,b]
  simp only [trace, Fin.sum_univ_two, hs]
  norm_num
  ring

end PairBound

end Milton.P11
