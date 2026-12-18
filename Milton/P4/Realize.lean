import Milton.P4.Partition
import Milton.P4.Spectrum
import Milton.P4.PlaneCut

/-!
# Realizing the local mixtures

At a split, match the two current means in a common normal direction.
A plane cut then gives the exact prescribed volume, with arbitrarily
small error after projection of the current.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix Patch Partition
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius

variable {L ε : ℝ} {S A B : Set T}

theorem jump_col (hs : MeasurableSet S) (ha : MeasurableSet A) (h : A ⊆ S)
    (U V : Mat) (θ : ℝ) (i : Ix) :
    col A U i + col (S \ A) V i - col S (θ • U + (1-θ) • V) i =
      vecField (fun j => ((U-V) j i:ℂ)) (mask A - (θ:ℂ) • mask S) := by
  apply PiLp.ext
  intro j
  change (U j i:ℂ) • indicator2 A + (V j i:ℂ) • indicator2 (S \ A) -
    ((θ • U + (1-θ) • V) j i:ℂ) • indicator2 S =
      ((U - V) j i:ℂ) • (indicator2 A - (θ:ℂ) • indicator2 S)
  rw [← indicator2_sub hs ha h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  module

theorem three_errors {a b x y m : W} (L : W →L[ℂ] W)
    (ha : ‖L (a-x)‖ < ε/3) (hb : ‖L (b-y)‖ < ε/3)
    (hc : ‖L (x+y-m)‖ < ε/3) : ‖L (a+b-m)‖ < ε := by
  rw [show a+b-m = (a-x) + (b-y) + (x+y-m) by abel, map_add, map_add]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  linarith only [ha,hb,hc, norm_add_le (L (a-x)) (L (b-y))]

/-- The signed area and trace are exact even before taking high frequencies. -/
structure Realizes (L ε : ℝ) (S : Set T) (F : Mat) (s : Sample Mat) (p : Partition) : Prop where
  reg : p.region = S
  clean : Clean L p
  matrix : ∀ i, p.field Label.F i = col S F i
  tr : p.scalar (fun l => l.F.trace) = (F.trace:ℂ) • mask S
  selected : p.total trU = (s.E id).trace * volume.real S
  area : p.total signed = s.E Milton.P4.area * volume.real S
  current : ∀ i, ‖G.starProjection (p.field Label.U i - col S (s.E id) i)‖ < ε

private theorem join_realizations {F : Mat} {l r : Sample Mat} {p q : Partition} {θ : ℝ}
    (hs : MeasurableSet S) (ha : MeasurableSet A) (h : A ⊆ S)
    (hm : volume.real A = θ * volume.real S)
    (hl : Realizes L (ε/3) A F l p) (hr : Realizes L (ε/3) (S \ A) F r q)
    (hc : ∀ i, ‖G.starProjection (vecField (fun j => ((l.E id-r.E id) j i:ℂ))
      (mask A - (θ:ℂ) • mask S))‖ < ε/3) :
    Realizes L ε S F (.mix θ l r) (.join p q) := by
  have hd : Disjoint A (S \ A) := disjoint_sdiff_right
  have hu : A ∪ (S \ A) = S := union_sdiff_cancel h
  have hm' : volume.real (S \ A) = (1-θ)*volume.real S := by
    have hv := measureReal_union (μ := volume) hd (hs.diff ha)
    rw [hu, hm] at hv
    linarith only [hv]
  refine ⟨?_, .join hl.clean hr.clean (by rw [hl.reg, hr.reg]; exact hd),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [region,hl.reg,hr.reg,hu]
  · intro i
    rw [field, hl.matrix, hr.matrix, ← col_union ha (hs.diff ha) hd, hu]
  · rw [Partition.scalar, hl.tr, hr.tr, ← smul_add]
    exact congrArg _ ((indicator2_union ha (hs.diff ha) hd).symm.trans (congrArg mask hu))
  · rw [total, hl.selected, hr.selected, hm, hm', Sample.E, trace_add, trace_smul,
      trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [total, hl.area, hr.area, hm, hm', Sample.E_mix]
    ring
  · intro i
    rw [field, Sample.E]
    refine three_errors G.starProjection (hl.current i) (hr.current i) ?_
    rw [jump_col hs ha h]
    exact hc i

theorem realize {F : Mat} {s : Sample Mat}
    (h : Mixture F s) (hF : 6 * ‖F‖ ≤ L)
    (hs : MeasurableSet S) (he : 0 < ε) :
    ∃ p : Partition, Realizes L ε S F s p := by
  induction h generalizing S ε with
  | atom U hu hp hz =>
    let l : Label := ⟨F,U⟩
    have hv : Label.Valid L l := ⟨hu,hp,hz,hF⟩
    exact ⟨.tile S l, rfl, .tile hs hv, fun _ => rfl, rfl, rfl, rfl,
      fun i => by simp only [field, Sample.E, id_eq, l, sub_self, map_zero, norm_zero]; exact he⟩
  | mix θ l r ht _ _ hn il ir =>
    have he' : 0 < ε/3 := by positivity
    obtain ⟨A,hA,ha,hm,hc⟩ := tangent_cut hs (l.E id-r.E id) hn θ ht _ he'
    obtain ⟨p,hp⟩ := il ha he'
    obtain ⟨q,hq⟩ := ir (hs.diff ha) he'
    exact ⟨_, join_realizations hs ha hA hm hp hq hc⟩

end Milton.P4.Spatial
