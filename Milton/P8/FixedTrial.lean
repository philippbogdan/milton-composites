import Milton.P8.Approx
import Milton.P8.DualExists
import Milton.P8.Gluing
import Milton.P8.Inserts
import Milton.P8.Packing
import Milton.P8.Repeat

/-!
Prescribe the exact fraction on a given lattice before taking a limit.
The template starts slightly below the desired solid fraction. A solid
remainder then corrects the fraction exactly, for the same geometry at
all primal and dual probes.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace

variable {d n : ℕ} {p : Phase} {D T B : Tensor d} {f ε δ : ℝ}

/-- Required total volume of all copies of a template of fraction u. -/
def fixedShare (f u : ℝ) : ℝ := (1-f)/(1-u)

theorem fixedShare_properties {u : ℝ} (hu : u < f) (hf1 : f < 1) :
    0 < fixedShare f u ∧ fixedShare f u < 1 ∧ 1 - fixedShare f u * (1-u) = f := by
  have hp := sub_pos.mpr (hu.trans hf1)
  refine ⟨div_pos (sub_pos.mpr hf1) hp, (div_lt_one hp).mpr (by linarith), ?_⟩
  rw [fixedShare, div_mul_cancel₀ _ hp.ne', sub_sub_cancel]

def fixedCost (f u ε x a : ℝ) : ℝ :=
  (1 - fixedShare f u) * x + fixedShare f u * (a + ε)

structure FixedTrial (p : Phase) (D T : Tensor d) (f ε : ℝ) (L : Lattice d)
    (F : Fin n → V d) (c : Cell d) (B : Tensor d) (u : ℝ) : Prop where
  lattice : c.lattice = L
  fraction : c.frac = f
  actual : response c p D B
  template : f - 2 * ε ≤ u ∧ u < f
  primal : ∀ i, quad B (F i) ≤ fixedCost f u ε (quad D (F i)) (quad T (F i))
  dual : ∀ i, 2 * quad T (F i) -
    fixedCost f u ε (quad D.inverse (T (F i))) (quad T (F i)) ≤ quad B (F i)

/-- The input joint fraction is strictly on the lower side. -/
theorem fixed_trial (hloc : LocalTests) (hd : dimOK d) (hD : pd D) (ht : pd T)
    (hf1 : f < 1) (hδ : 0 < δ) (hδε : δ < ε) (hj : T ∈ joint p D (f-δ))
    (L : Lattice d) (F : Fin n → V d) :
    ∃ c B u, FixedTrial p D T f ε L F c B u := by
  obtain ⟨U,hU⟩ := joint_insert hloc hd hD ht hj (fun c => dual_characterization c p)
    F (fun i => T (F i)) (half_pos hδ)
  have hu : f - 2*ε ≤ cubeFrac U ∧ cubeFrac U < f := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hU.fraction
    constructor <;> linarith
  obtain ⟨hs,hs',he⟩ := fixedShare_properties hu.2 hf1
  obtain ⟨m,q,hq,hshare⟩ := pack_exact hd L hs hs'
  obtain ⟨c,hc⟩ := fill_cells (fullCell L) q hq (fun _ => subset_univ _)
    (fun _ => U) (fun _ => hU.inside) (fun _ => hU.measurable)
  obtain ⟨B,hB⟩ := response_exists c p hD
  have hε : δ/2 ≤ ε := (half_le_self hδ.le).trans hδε.le
  refine ⟨c,B,cubeFrac U,hc.lattice,?_,hB,hu,?_,?_⟩
  · rw [hc.const_frac, fullCell_frac]
    exact (congrArg (fun s => 1 - s * (1-cubeFrac U)) hshare).trans he
  · intro i
    obtain ⟨z,hz,hcost⟩ := hU.upper i
    have hp := hc.const_primal hB hz
    rw [fullCell_frac] at hp
    change quad B (F i) ≤ (1 - ∑ j, (q j).share) * quad D (F i) +
      (∑ j, (q j).share) * cubeCost U D z at hp
    rw [hshare] at hp
    exact hp.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hcost.trans (add_le_add le_rfl hε)) hs.le))
  · intro i
    obtain ⟨z,hz,hu',hcost⟩ := hU.lower i
    change cubeCost U D.inverse z ≤ quad T.inverse (T (F i)) + δ/2 at hcost
    rw [quad, inverse_apply ht, real_inner_comm, ← quad] at hcost
    have hy : dual (fullCell L) p (T (F i)) (fun _ => T (F i)) :=
      ⟨primal_const _ _ _, Eventually.of_forall fun x hx => (hx (mem_univ x)).elim⟩
    obtain ⟨y,hy',hey⟩ := hc.const_dual D.inverse hy
      (fun _ => Eventually.of_forall fun _ _ => rfl) hz hu'
    have hb := dual_bound hD hB hy' (F i)
    rw [hey, energy_const, ← sub_mul, fullCell_frac, ← quad] at hb
    change 2 * quad T (F i) - ((1 - ∑ j, (q j).share) * quad D.inverse (T (F i)) +
      (∑ j, (q j).share) * cubeCost U D.inverse z) ≤ quad B (F i) at hb
    rw [hshare] at hb
    exact le_trans (sub_le_sub_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hcost.trans (add_le_add le_rfl hε)) hs.le)) _) hb

theorem fixed_trial_of_strict (hloc : LocalTests) (hd : dimOK d)
    (hD : pd D) (ht : pd T) (hf : 0 < f) (hf1 : f < 1) (hT : strictBound p D f T)
    (hj : ∀ g, 0 < g → g < 1 → strictBound p D g T → T ∈ joint p D g)
    (L : Lattice d) (F : Fin n → V d) (hε : 0 < ε) :
    ∃ c B u, FixedTrial p D T f ε L F c B u := by
  obtain ⟨δ,⟨hδf,hδs⟩,hδ,hδε⟩ := ((strict_shift hf hf1 hT).and
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε)).exists
  exact fixed_trial hloc hd hD ht hf1 hδ hδε
    (hj _ (sub_pos.mpr hδf) (by linarith) hδs) L F

end Milton.P8
