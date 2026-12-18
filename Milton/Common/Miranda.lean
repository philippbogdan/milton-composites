import Milton.Common.CubeParity
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Poincaré-Miranda on a finite real cube. The proof uses the cubical
parity lemma and uniform continuity of the measured response. -/

noncomputable section
namespace Milton.Miranda
open Set CubeParity

variable {ι : Type}

def box (ι : Type) : Set (ι → ℝ) := Icc (fun _ => -1) (fun _ => 1)

theorem mem_box {x : ι → ℝ} : x ∈ box ι ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [box, mem_Icc, Pi.le_def, forall_and]

private def scale (N : ℕ) (x : Point ι) (i : ι) : ℝ :=
  2 * (min (x i) N : ℕ) / (N:ℝ) - 1

private theorem scale_mem {N : ℕ} (hN : 0 < (N:ℝ)) (x : Point ι) : scale N x ∈ box ι := by
  apply mem_box.mpr
  intro i
  have hv : ((min (x i) N : ℕ):ℝ) ≤ N := Nat.cast_le.mpr (min_le_right _ _)
  unfold scale
  have hu : 2 * ((min (x i) N : ℕ):ℝ) / (N:ℝ) ≤ 2 :=
    (div_le_iff₀ hN).mpr (by linarith)
  have hl : 0 ≤ 2 * ((min (x i) N : ℕ):ℝ) / (N:ℝ) := by positivity
  constructor <;> linarith

variable [Fintype ι]

private theorem scale_close [DecidableEq ι] {N : ℕ} (hN : 0 < (N:ℝ))
    {x y : Point ι} (hx : ∀ i, x i < N) (hy : Vertex Finset.univ x y)
    {δ : ℝ} (hd : 0 < δ) (hn : 2 / (N:ℝ) < δ) :
    dist (scale N x) (scale N y) < δ := by
  refine (dist_pi_lt_iff hd).mpr fun i => ?_
  have hi : x i ≤ y i ∧ y i ≤ x i + 1 := by simpa using hy i
  have hy' : y i ≤ N := hi.2.trans (hx i)
  rw [Real.dist_eq, scale, scale, min_eq_left (hx i).le, min_eq_left hy', sub_sub_sub_cancel_right,
    ← sub_div, abs_div, abs_of_pos hN]
  refine lt_of_le_of_lt ((div_le_div_iff_of_pos_right hN).mpr ?_) hn
  have h1 : (x i : ℝ) ≤ y i := Nat.cast_le.mpr hi.1
  have h2 : (y i : ℝ) ≤ x i + 1 := by exact_mod_cast hi.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A continuous map with each coordinate nonpositive on one face and
nonnegative on its opposite has a common zero. -/
theorem intermediate {f : (ι → ℝ) → ι → ℝ} (hc : ContinuousOn f (box ι))
    (lo : ∀ x ∈ box ι, ∀ i, x i = -1 → f x i ≤ 0)
    (hi : ∀ x ∈ box ι, ∀ i, x i = 1 → 0 ≤ f x i) :
    ∃ x ∈ box ι, f x = 0 := by
  classical
  have hK : IsCompact (box ι) := isCompact_Icc
  by_contra! hnone
  obtain ⟨ε,hε,hmin⟩ := hK.exists_forall_le' hc.norm
    (fun x hx => norm_pos_iff.mpr (hnone x hx))
  obtain ⟨δ,hδ,hc'⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / δ)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hs : 2 / (N:ℝ) < δ :=
    (div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  let c : Colors ι := fun i x => if x i = N ∨ 0 < f (scale N x) i then 1 else 0
  have hl (i : ι) (x : Point ι) (hx : x i = 0) : c i x = 0 := by
    have hv : scale N x i = -1 := by simp [scale,hx]
    exact ite_eq_right (not_or.mpr ⟨fun e => (Nat.cast_pos.mp hn).ne' (e.symm.trans hx),
      not_lt.mpr (lo _ (scale_mem hn x) _ hv)⟩)
  have hu (i : ι) (x : Point ι) (hx : x i = N) : c i x = 1 :=
    ite_eq_left (Or.inl hx)
  obtain ⟨x,hx,hcol⟩ := exists_multicolored c hl hu
  have hsm (i : ι) {y : Point ι} (hy : Vertex Finset.univ x y) :
      -ε < f (scale N x) i - f (scale N y) i ∧
        f (scale N x) i - f (scale N y) i < ε := by
    have he := hc' _ (scale_mem hn x) _ (scale_mem hn y) (scale_close hn hx hy hδ hs)
    exact abs_lt.mp (by rw [← Real.dist_eq]; exact (dist_pi_lt_iff hε).mp he i)
  apply (hmin _ (scale_mem hn x)).not_gt
  refine (pi_norm_lt_iff hε).mpr fun i => ?_
  obtain ⟨y,hy,h0⟩ := hcol i 0
  obtain ⟨z,hz,h1⟩ := hcol i 1
  have hpos : 0 ≤ f (scale N y) i := by
    have he : y i = N ∨ 0 < f (scale N y) i := by
      by_contra hn'
      exact h0 (ite_eq_right hn')
    rcases he with he | he
    · apply hi _ (scale_mem hn y)
      rw [scale, he, min_self]
      field_simp
      ring
    · exact he.le
  have hneg : f (scale N z) i ≤ 0 := not_lt.mp fun ht => h1 (ite_eq_left (Or.inr ht))
  rw [Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith only [(hsm i hy).1,hpos],by linarith only [(hsm i hz).2,hneg]⟩

/-- The form used in exact tuning. The measured map is uniformly closer
than the linear scale to that scale times the identity. -/
theorem solve {f : (ι → ℝ) → ι → ℝ} {r : ℝ}
    (hc : ContinuousOn f (box ι))
    (he : ∀ x ∈ box ι, ∀ i, |f x i - r * x i| < r) :
    ∃ x ∈ box ι, f x = 0 := by
  apply intermediate hc
  · intro x hx i hi
    have h := (abs_lt.mp (he x hx i)).2
    rw [hi] at h
    linarith
  · intro x hx i hi
    have h := (abs_lt.mp (he x hx i)).1
    rw [hi] at h
    linarith

/-- Brouwer's fixed-point theorem in the same cube. -/
theorem fixed_point {g : (ι → ℝ) → ι → ℝ} (hc : ContinuousOn g (box ι))
    (hg : MapsTo g (box ι) (box ι)) : ∃ x ∈ box ι, g x = x := by
  obtain ⟨x,hx,he⟩ := intermediate (continuousOn_id.sub hc)
    (fun x hx i h => sub_nonpos.mpr (h.le.trans ((mem_box.mp (hg hx) i).1)))
    (fun x hx i h => sub_nonneg.mpr (((mem_box.mp (hg hx) i).2).trans h.ge))
  exact ⟨x,hx,(sub_eq_zero.mp he).symm⟩

end Milton.Miranda
