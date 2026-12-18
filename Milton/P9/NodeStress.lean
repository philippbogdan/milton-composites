import Milton.P9.BranchBands
import Milton.P9.BranchBoxes

/-!
# Bounded stress in one branching joint

Superpose one compact correction for each bending band and one for the
child boxes. The supports are disjoint in the axial coordinate. The
bound is fixed before choosing the rod pressure, hence before its mesh.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {p q : ℝ → ℝ} {B C : ℝ} {σ : Field d}

def singleProfile (k : Fin d) (p q : ℝ → ℝ) : Cross d :=
  fun j => if j = k then q else p

structure Routed (i : Fin d) (p q : ℝ → ℝ) (σ : Field d) (C : ℝ) : Prop where
  regular : LocalCorrection σ
  bound : ∀ x, ‖σ x‖ ≤ C
  middle : ∀ x, |x i| ≤ radius d →
    background i p x + σ x = background i (children d p) x
  band : ∀ k, ∀ x, x i ∈ Icc (start k) (stop k) →
    background i p x + σ x = load i (singleProfile k p q) x

theorem Routed.transmit (h : Routed i p q σ C) (ht : tsupport p ⊆ Ioo (-1) 1)
    (a : Child i) {x : X d} (hx : x ∈ barBox d) :
    background i p (put a x) + σ (put a x) = gain d • background i p x :=
  (h.middle _ (put_middle a hx)).trans (children_put ht a hx)

theorem Routed.rods (h : Routed i p q σ C) {x : X d} (hx : x ∈ carrier i p σ)
    {k : Fin d} (hk : k ≠ i) (ht : x i ∈ Ioo (start k) (stop k)) :
    x k ∈ tsupport q := by
  simpa [singleProfile] using carrier_rod (h.band k) hx ht hk

theorem sum_correct (τ : Fin d → Field d) (h : ∀ k, LocalCorrection (τ k))
    (s : Finset (Fin d)) : LocalCorrection (fun x => ∑ k ∈ s, τ k x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact correction_zero d
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact correction_add (h k) ih

theorem routing (i : Fin d) (hB : 0 < B) (hp : Pressure B p) :
    ∃ C : ℝ, 0 < C ∧ ∀ q, Pressure B q → ∃ σ, Routed i p q σ C := by
  obtain ⟨K,hK,hf⟩ := children_pressure d hp
  obtain ⟨D,hD,hc⟩ := band_exists i (hB.trans_le (le_max_left B K))
    (l := -1/2) (r := 1/2) (a := -radius d) (b := radius d)
    (by norm_num) (by linarith [(size d).2]) (size d).2 (by norm_num)
  obtain ⟨τ,hτ⟩ := hc p (fun _ => children d p) (hp.mono (le_max_left _ _))
    (fun _ => hf.mono (le_max_right _ _))
  have he (k : Fin d) :
      ∃ A : ℝ, 0 < A ∧ ∀ q, Pressure B q → ∃ σ,
        Band i (lo k) (start k) (stop k) (hi k) p (singleProfile k p q) σ A := by
    obtain ⟨hl,ha,_,hb,hr⟩ := ticks k
    obtain ⟨A,hA,hk⟩ := band_exists i hB (by linarith : -1 ≤ lo k) ha hb (by linarith)
    refine ⟨A,hA,fun q hq => hk _ _ hp fun j => ?_⟩
    unfold singleProfile
    split
    · exact hq
    · exact hp
  choose A hA ha using he
  have hsum : 0 ≤ ∑ k, A k := Finset.sum_nonneg fun k _ => (hA k).le
  refine ⟨D + ∑ k, A k,add_pos_of_pos_of_nonneg hD hsum,fun q hq => ?_⟩
  choose σ hσ using fun k => ha k q hq
  refine ⟨fun x => τ x + ∑ k, σ k x,correction_add hτ.regular
    (sum_correct σ (fun k => (hσ k).regular) Finset.univ),?_,?_,?_⟩
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (hτ.bound x)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hσ k).bound x)))
  · intro x hx
    have hz : ∑ k, σ k x = 0 :=
      Finset.sum_eq_zero fun k _ => (hσ k).outside x (middle_off k hx)
    rw [hz,add_zero]
    exact hτ.through _ (abs_le.mp hx)
  · intro k x hx
    have hz : ∑ j, σ j x = σ k x := Finset.sum_eq_single k
      (fun j _ hj => (hσ j).outside x (disjoint_band hj hx)) (by simp)
    rw [hz,hτ.outside x (child_off k hx),zero_add]
    exact (hσ k).through x hx

end Milton.P9.Branch.Cell
