import Milton.P9.Response
import Milton.P9.RigidCover

/-!
# From rigid pieces to a single periodic base

The open set in the motion hypothesis works for every permitted strain.
Choose a closed periodic cover once in that set, with all bar interiors
removed. Generator stresses restrict to the same cover outside the bars.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff InnerProductSpace
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Lattice d} {a : X d} {A K : Set (X d)} {R : Submodule ℝ (V d)}
  {q : ι → Bar d} {p : ℝ → ℝ} {B C δ : ℝ}

def RigidBed (R : Submodule ℝ (V d)) (L : Lattice d) (A : Set (X d)) (q : ι → Bar d) : Prop :=
  ∃ U : Set (X d), IsOpen U ∧ periodic L (fun x => x ∈ U) ∧ A ⊆ U ∧
    ∀ E ∈ Rᗮ, ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ periodic L w ∧
      (∀ x ∈ U, trialStrain E w x = 0) ∧ ∀ j, (q j).ends E w

structure Bed (R : Submodule ℝ (V d)) (L : Lattice d) (A K : Set (X d))
    (a : X d) (q : ι → Bar d) (B δ : ℝ) : Prop where
  compact : IsCompact A
  openK : IsOpen K
  inside : K ⊆ openPeriod L
  core : K ⊆ A
  large : 1 - δ ≤ (periodMeasure L).real K
  stay : ∀ j, (q j).region ⊆ shifted L a
  separate : Pairwise fun j k => Disjoint (q j).region (q k).region
  clear : ∀ x ∈ K, ∀ j, x ∉ orbit L (q j).region
  slopes : ∀ j, ‖(q j).b‖ ≤ B
  small : (∑ j, (q j).r ^ d) ≤ δ * volume.real (openPeriod L)
  motion : RigidBed R L A q

namespace Bed

omit [Fintype ι] in
theorem cover_support {c : Cell d} (hL : c.lattice = L)
    (ha : ∀ x ∈ A, (∀ j, x ∉ orbit L (interior (q j).region)) → x ∈ c.solid)
    (x : X d) (hx : x ∈ orbit L A ∨ ∃ j, inBar L (q j) x) :
    x ∈ c.solid ∨ ∃ j, inBar L (q j) x := by
  by_cases hb : ∃ j, inBar L (q j) x
  · exact Or.inr hb
  obtain ⟨n,hn⟩ := hx.resolve_right hb
  left
  have hp := c.repeats n x
  rw [hL] at hp
  apply hp.mp
  refine ha _ hn (fun j hj => hb ⟨j,?_⟩)
  exact orbit_mono interior_subset ((orbit_per L _ n x).mp hj)

theorem frame (h : Bed R L A K a q B δ) {s : κ → V d} {D : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hg : ∀ H ∈ R, ∃ t : κ → ℝ, (∀ k, |t k| ≤ D*‖H‖) ∧ H = ∑ k, t k • s k)
    (hy : ∀ k, ∃ y, BarField L A K q p C (s k) y) :
    ∃ c : Cell d, c.lattice = L ∧ BarFrame R p (B+(Fintype.card κ:ℝ)*D*C) δ c K a q := by
  obtain ⟨U,ho,hp,hA,hm⟩ := h.motion
  obtain ⟨c,hL,hfin,hc,hclear,ha⟩ := rigid_cover q h.stay h.compact ho hp hA
  have hb : B ≤ B+(Fintype.card κ:ℝ)*D*C := le_add_of_nonneg_right (by positivity)
  have hd : (Fintype.card κ:ℝ)*D*C ≤ B+(Fintype.card κ:ℝ)*D*C := le_add_of_nonneg_left hB
  have hav : c.avg = periodMeasure L := by rw [Cell.avg,hL]
  refine ⟨c,hL,h.openK,?_,?_,?_,hfin,?_,h.separate,hclear,
    fun j => (h.slopes j).trans hb,?_,?_,?_⟩
  · rw [hL]
    exact h.inside
  · exact fun x hx => ha x (h.core hx)
      (fun j hj => h.clear x hx j (orbit_mono interior_subset hj))
  · rw [hav]
    exact h.large
  · rw [hL]
    exact h.stay
  · rw [hL]
    exact h.small
  · intro E hE
    obtain ⟨w,hw,hper,hz,he⟩ := hm E hE
    exact ⟨w,hw,by rwa [hL],fun x hx => hz x (hc hx),he⟩
  · intro H hH
    obtain ⟨t,ht,he⟩ := hg H hH
    obtain ⟨y,hf⟩ := BarField.combine hC hy t ht he
    have hbound := mul_le_mul_of_nonneg_right hd (norm_nonneg H)
    refine ⟨y,hf.smooth,by rw [hL]; exact hf.per,by rw [hav]; exact hf.mean,hf.div,hf.center,
      fun x => (hf.bound x).trans hbound,?_,?_⟩
    · rw [hL]
      exact fun x hx => cover_support hL ha x (hf.support x hx)
    · intro j
      obtain ⟨a,ha,hp⟩ := hf.axial j
      exact ⟨a,ha.trans hbound,hp⟩

end Bed
end Milton.P9
