import Milton.P9.BarAffine
import Milton.P9.BarSolid
import Milton.P9.BarEnergy

/-!
# Carrying the prescribed load through all inserted joints

The axial pressure already present in a straight bar combines exactly
with the transformed local correction. Outside the new solid they cancel
pointwise, or eventually pointwise along fixed-joint approximants.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {B δ : ℝ} {c : Cell d} {K : Set (X d)}
  {J : ι → Set (X d)}

theorem LocalCorrection.compact {σ : Field d} (h : LocalCorrection σ) : HasCompactSupport σ :=
  (barBox_compact d).of_isClosed_subset (isClosed_tsupport _) (h.inside.trans interior_subset)

namespace Bar
variable (q : Bar d) {t A C : ℝ} {σ τ : Field d}

def repair (t : ℝ) (σ : Field d) : Field d :=
  fun x => t • q.act (σ (q.coord x))

theorem repair_sub (t : ℝ) (σ τ : Field d) (x : X d) :
    q.repair t σ x - q.repair t τ x = q.repair t (fun z => σ z - τ z) x := by
  simp only [repair,map_sub,smul_sub]

theorem repair_at (t : ℝ) (σ : Field d) (z : X d) :
    q.repair t σ (q.point z) = t • q.act (σ z) := by rw [repair,q.coord_point]

theorem repair_stress (t : ℝ) (hs : LocalCorrection σ) : BarStress q (q.repair t σ) := by
  let g := fun x => q.act (σ (q.coord x))
  have hg : ContDiff ℝ ∞ g := q.act.contDiff.comp (hs.smooth.comp q.smooth_coord)
  have ht : Function.support (q.repair t σ) ⊆ q.point '' tsupport σ := by
    intro x hx
    refine ⟨q.coord x,subset_tsupport _ ?_,q.point_coord x⟩
    intro he
    exact hx (by simp [repair,he])
  have hc := (show IsCompact (tsupport σ) from hs.compact).image q.smooth_point.continuous
  refine ⟨⟨hg.const_smul t,(closure_minimal ht hc.isClosed).trans ?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact q.point_interior (hs.inside hz)
  · intro x i
    change divStress (fun y => t • g y) x i = 0
    rw [divStress_smul hg,Pi.smul_apply]
    exact (congrArg (t • ·) (q.act_div hs.smooth hs.div x i)).trans (smul_zero _)

theorem repair_zero {z : X d} {y : Field d}
    (hy : y (q.point z) = t • q.profile p z)
    (hz : background q.i p z + σ z = 0) :
    y (q.point z) + q.repair t σ (q.point z) = 0 := by
  rw [hy,q.repair_at,← q.act_background,← smul_add,← map_add,hz,map_zero,smul_zero]

structure Control (A : ℝ) : Prop where
  norm : ‖q.act‖ ≤ A
  cost : ∀ σ : Field d, Continuous σ → HasCompactSupport σ →
    (∫ x, ‖q.act (σ (q.coord x))‖^2) ≤ A * q.r^d * (∫ x, ‖σ x‖^2)

theorem control_exists (d : ℕ) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : Bar d, ‖q.b‖ ≤ B → q.Control A := by
  obtain ⟨A,ha,h⟩ := act_bounds d B
  exact ⟨A,ha,fun q hq => ⟨(h q hq).1,(h q hq).2⟩⟩

variable {q}

theorem Control.repair_bound (hq : q.Control A) (hc : ∀ x, ‖σ x‖ ≤ C)
    (t : ℝ) (x : X d) : ‖q.repair t σ x‖ ≤ |t| * (A*C) := by
  rw [repair,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  exact (q.act.le_opNorm _).trans
    (mul_le_mul hq.norm (hc _) (norm_nonneg _) ((norm_nonneg q.act).trans hq.norm))

theorem Control.repair_cost (hq : q.Control A) (t : ℝ)
    (hs : Continuous σ) (hc : HasCompactSupport σ) :
    (∫ x, ‖q.repair t σ x‖^2) ≤ t^2 * (A * q.r^d) * (∫ x, ‖σ x‖^2) := by
  simp only [repair,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq.cost σ hs hc) (sq_nonneg _)

theorem Control.cauchy (hq : q.Control A) (ha : 0 < A) (t : ℝ)
    {σ : ℕ → Field d} (hs : ∀ n, LocalCorrection (σ n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖σ n x - σ m x‖^2) ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∫ x, ‖q.repair t (σ n) x - q.repair t (σ m) x‖^2) ≤ ε := by
  let C := t^2 * (A * q.r^d)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (mul_nonneg ha.le (pow_nonneg q.pos.le _))
  obtain ⟨N,hN⟩ := hc (ε/(C+1)) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  simp_rw [repair_sub]
  have h := hq.repair_cost t ((hs n).smooth.continuous.sub (hs m).smooth.continuous)
    ((hs n).compact.sub (hs m).compact)
  refine h.trans ?_
  calc
    _ ≤ C * (ε/(C+1)) := mul_le_mul_of_nonneg_left (hN n hn m hm) hC
    _ ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith

end Bar

namespace BarFrame
variable {q : ι → Bar d} {y : Field d} {t : ι → ℝ} {σ : ℕ → ι → Field d}
variable (h : BarFrame R p B δ c K a q)
include h

theorem patched_vanish (hp : periodic c.lattice y)
    (hy : ∀ x, y x ≠ 0 → x ∈ c.solid ∨ ∃ j, inBar c.lattice (q j) x)
    (ht : ∀ j, ∀ z ∈ barBox d, y ((q j).point z) = t j • (q j).profile p z)
    (hs : ∀ n j, LocalCorrection (σ n j))
    (hz : ∀ j, ∀ z ∈ barBox d \ J j, ∀ᶠ n in atTop,
      background (q j).i p z + σ n j z = 0)
    (x : X d) (hx : x ∉ augmented c q J) :
    ∀ᶠ n in atTop, patched c.lattice a y (fun j => (q j).repair (t j) (σ n j)) x = 0 := by
  have hu (n j) : OnBar (q j) ((q j).repair (t j) (σ n j)) :=
    ((q j).repair_stress (t j) (hs n j)).toOnBar
  by_cases he : ∃ j, inBar c.lattice (q j) x
  · obtain ⟨j,m,z,hz',he⟩ := he
    have hj : z ∉ J j := fun hm => hx (Or.inr (mem_iUnion.mpr ⟨j,m,z,hm,he⟩))
    have hx' : (q j).point z ∈ (q j).region := ⟨z,hz',rfl⟩
    filter_upwards [hz j z ⟨hz',hj⟩] with n hn
    rw [← patched_periodic hp _ _ m x,← he,(h.patched_local y (hu n) hx').eq_of_nhds]
    exact (q j).repair_zero (ht j z hz') hn
  · have hyx : y x = 0 := by_contra fun h' => hx (Or.inl ((hy x h').resolve_right he))
    have hoff (j) : x ∉ orbit c.lattice (interior (q j).region) :=
      fun h' => he ⟨j,orbit_mono interior_subset h'⟩
    filter_upwards with n
    rw [patched,(h.insertions_off (hu n) hoff).eq_of_nhds,hyx,add_zero]

end BarFrame
end Milton.P9
