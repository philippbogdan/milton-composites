import Milton.P7.Transfer

/-! The central contact of the periodic quadratic obstacle is convex and
stays strictly inside its period square. -/

noncomputable section
namespace Milton.P7

open Set MeasureTheory Filter Metric
open scoped Topology

/-- A pointwise supporting cap (or flat piece) suffices for semiconvexity. -/
lemma semi_of_support {f : Plane → ℝ}
    (h : ∀ z, ∃ g, Semi g ∧ g ≤ f ∧ g z = f z) : Semi f := by
  intro x y a b ha hb hab
  obtain ⟨g, hg, hgf, he⟩ := h (a • x + b • y)
  rw [← he]
  exact (hg x y a b ha hb hab).trans <| add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left (hgf x) ha)
      (mul_le_mul_of_nonneg_left (hgf y) hb)) _

def outerObstacle (x : Plane) := cap 0 0 (reprPt (projected x))

lemma outer_periodic : PeriodicOnPlane outerObstacle := by
  intro p hp x
  simp [outerObstacle, hp]

lemma outer_major {p : Plane} (hp : projected p = 0) : cap p 0 ≤ outerObstacle := by
  intro x
  have h := nearest_tile (reprPt_mem (projected x)) (x-p) (by simp [hp])
  unfold outerObstacle cap
  rw [dist_eq_norm, dist_zero_right]
  linarith

lemma outer_support (x : Plane) : ∃ p, projected p = 0 ∧ cap p 0 x = outerObstacle x := by
  refine ⟨x - reprPt (projected x), by simp, ?_⟩
  unfold outerObstacle cap
  rw [dist_eq_norm, sub_sub_cancel, dist_zero_right]

lemma outer_semi : Semi outerObstacle := by
  apply semi_of_support
  intro x
  obtain ⟨p, hp, he⟩ := outer_support x
  exact ⟨cap p 0, semi_cap p 0, outer_major hp, he⟩

lemma outer_bounds (x : Plane) : |outerObstacle x| ≤ 1 := by
  unfold outerObstacle cap
  rw [dist_zero_right, abs_le]
  have hb := tile_norm_le (reprPt_mem (projected x))
  constructor <;> nlinarith [norm_nonneg (reprPt (projected x))]

abbrev OuterSolution := Obstacle outerObstacle (16/9)

theorem outer_solution : Nonempty OuterSolution :=
  obstacle_nonempty outer_semi outer_periodic outer_bounds (by norm_num)

def outerClosed (u : OuterSolution) := {x | u.v x = cap 0 0 x}

lemma outerClosed_closed (u : OuterSolution) : IsClosed (outerClosed u) :=
  isClosed_eq u.continuous (cap_continuous _ _)

lemma outerClosed_convex (u : OuterSolution) : Convex ℝ (outerClosed u) :=
  u.semi.contact ((outer_major projected_zero).trans u.major)

lemma outerClosed_strict (u : OuterSolution) {x : Plane} (hx : x ∈ outerClosed u)
    {p : Plane} (hp : projected p = 0) (hne : p ≠ 0) : cap p 0 x < cap 0 0 x := by
  change u.v x = cap 0 0 x at hx
  have hle : cap p 0 x ≤ u.v x := (outer_major hp x).trans (u.major x)
  rw [← hx]
  refine lt_of_le_of_ne hle ?_
  intro he
  exact hne (u.separated (outer_major hp) (outer_major projected_zero) he.symm hx)

lemma outerClosed_square (u : OuterSolution) : outerClosed u ⊆ square := by
  intro x hx i
  have hne : dir i ≠ 0 := by
    intro hz
    have := norm_dir i
    simp [hz] at this
  have hp := outerClosed_strict u hx (projected_dir i) hne
  have hm := outerClosed_strict u hx (p := -(dir i)) (by simp) (neg_ne_zero.mpr hne)
  unfold cap at hp hm
  rw [dist_eq_norm, dist_zero_right, norm_sub_sq_real, inner_dir, norm_dir] at hp
  rw [dist_eq_norm, dist_zero_right, norm_sub_sq_real, inner_neg_right, inner_dir, norm_neg, norm_dir] at hm
  constructor <;> linarith

lemma outer_free (u : OuterSolution) {x : Plane} (hx : x ∈ tile) (h : x ∉ outerClosed u) :
    ∀ᶠ n in atTop, lap (u.h n) (u.f n) x = 16/9 * (u.h n)^2 := by
  apply u.free
  refine lt_of_le_of_ne (u.major x) ?_
  intro he
  apply h
  change u.v x = cap 0 0 x
  rw [← he, outerObstacle, reprPt_projected hx]

end Milton.P7
