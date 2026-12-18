import Milton.P8.Residual
import Milton.P8.Holes

/-! Continuous dependence of a smooth correction on the moving dilation.
The norm ratio is bounded independently of how small the new box is. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {p : Phase} {g : Field d}
  {α : Type} [MetricSpace α] {q : α → Patch c.lattice}

theorem Piece.bound (h : Piece c p g) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedCube d).exists_bound_of_continuousOn h.cont.continuousOn
  refine ⟨max 0 C,fun x => ?_⟩
  by_cases hz : g x = 0
  · rw [hz,norm_zero]
    exact le_max_left _ _
  · exact (hC x (openCube_subset d (h.support (subset_tsupport g hz)))).trans (le_max_right _ _)

theorem Piece.norm_sq (h : Piece c p g) (r : Patch c.lattice) :
    ‖h.atPatch r‖ ^ 2 ≤ ∫ x in openCube d, ‖g x‖ ^ 2 := by
  have ht : tsupport (fun x => ‖g x‖ ^ 2) ⊆ openCube d :=
    (tsupport_comp_subset (g := fun z : V d => ‖z‖ ^ 2) (by simp) g).trans h.support
  have he := r.integral_liftField ht (h.cont.norm.pow 2)
  have hs : r.share ≤ 1 := measureReal_le_one (μ := c.avg)
  rw [Piece.atPatch,asLp_sq]
  exact he.trans_le (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hs)

theorem continuous_coord {L : Lattice d} {q : α → Patch L}
    (hb : Continuous (fun x => (q x).base)) (hs : Continuous (fun x => (q x).side))
    (y : X d) : Continuous (fun x => (q x).coord y) :=
  (hs.inv₀ (fun x => (q x).side_pos.ne')).smul (continuous_const.sub hb)

theorem Piece.continuous_atPatch (h : Piece c p g)
    (hb : Continuous (fun x => (q x).base)) (hs : Continuous (fun x => (q x).side)) :
    Continuous (fun x => h.atPatch (q x)) := by
  obtain ⟨C,hC⟩ := h.bound
  rw [continuous_iff_continuousAt]
  intro a
  let w (x : α) := (q x).liftField g
  let E (x : α) (y : X d) := ‖w x y - w a y‖ ^ 2
  have hm (x) : AEStronglyMeasurable (E x) c.avg :=
    ((primal_atMean (h.admissible (q x))).2.1.aestronglyMeasurable.sub
      (primal_atMean (h.admissible (q a))).2.1.aestronglyMeasurable).norm.pow 2
  have bd (x y) : ‖E x y‖ ≤ (C+C)^2 := by
    dsimp only [E]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) _
  have ht (y : X d) : Tendsto (fun x => E x y) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun x => w x y) :=
      h.cont.comp (continuous_coord hb hs (wrap c.lattice y))
    simpa [E] using (((hc.tendsto a).sub_const (w a y)).norm.pow 2)
  have he := tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2)
    (Eventually.of_forall hm) (Eventually.of_forall fun x => ae_of_all _ (bd x))
    (integrable_const _) (Eventually.of_forall ht)
  rw [integral_zero] at he
  have hlim := he.sqrt
  rw [Real.sqrt_zero] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hlim.congr' (Eventually.of_forall fun x => ?_)
  simp only [E,w]
  rw [← L2_dist_sq _ _ (h.ae_atPatch (q x)) (h.ae_atPatch (q a))]
  exact Real.sqrt_sq (dist_nonneg (x := h.atPatch (q x)) (y := h.atPatch (q a)))

end Milton.P8.Transport
