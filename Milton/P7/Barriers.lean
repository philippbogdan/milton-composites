import Milton.P7.InnerCap

/-!
Two quadratic comparisons for the inner solution. The first pins it to
zero outside the filled body. The second pins it to each cap on an explicit
ball. Both comparison functions have Laplacian one on every mesh.
-/

noncomputable section
namespace Milton.P7.Packing

open Set Metric Filter
open scoped Topology

variable {O : Set Plane} (P : Packing O)

private lemma dist_sq_split {d : ℝ} {a b : Plane} (hd : 0 ≤ d) (h : d ≤ dist a b)
    (z : Plane) : d^2 ≤ 2 * (dist z a ^ 2 + dist z b ^ 2) := by
  have e := pow_le_pow_left₀ hd (h.trans (dist_triangle_left a b z)) 2
  nlinarith only [e, sq_nonneg (dist z a - dist z b)]

private lemma depth_shift (i : ℕ) {x p : Plane} (hx : x-p ∉ O) :
    depth O (P.c i) ≤ dist (P.c i + p) x := by
  rw [← dist_sub_eq_dist_add_right]
  exact depth_le hx

/-- Every term in the periodic maximum is below this paraboloid. -/
lemma exterior_bound (ho : IsOpen O) (hs : O ⊆ square) {x : Plane}
    (hx : projected x ∉ projected '' O) :
    P.obstacle ≤ fun y => 0 + (-(1/2:ℝ)) * cap x 0 y := by
  intro y
  rcases P.support ho hs y with he | ⟨i, p, hp, he⟩
  · rw [he]
    unfold cap
    linarith [sq_nonneg (dist y x)]
  have hxp : x-p ∉ O := by
    intro h
    exact hx ⟨x-p, h, by simp [hp]⟩
  have h₁ : 0 ≤ depth O (P.c i) := infDist_nonneg
  have hd := dist_sq_split h₁ (P.depth_shift i hxp) y
  rw [he]
  unfold cap height
  linarith [sq_nonneg (dist y x), sq_nonneg (dist y (P.c i + p))]

lemma exterior_zero (ho : IsOpen O) (hs : O ⊆ square) (u : P.Solution) (n : ℕ)
    {x : Plane} (hx : projected x ∉ projected '' O) : u.f n x = 0 := by
  apply le_antisymm _ ((P.obstacle_nonneg x).trans ((u.sol n).major x))
  have he := (u.sol n).compare _ (P.exterior_bound ho hs hx) (by
    intro z
    rw [lap_linear, lap_const, lap_cap]
    linarith [sq_nonneg (u.h n)]) x
  simpa [cap] using he

private lemma not_mem_shifted (hs : O ⊆ square) {x p : Plane} (hx : x ∈ O)
    (hp : projected p = 0) (hne : p ≠ 0) : x + p ∉ O := by
  intro h'
  have he : projected (x+p) = projected x := by simp [hp]
  have he' := projected_inj (square_tile (hs h')) (square_tile (hs hx)) he
  exact hne (add_eq_left.mp he')

/-- The spacing and the Lipschitz estimate for the cap heights continue
to hold across the sides of the period cell. -/
private lemma depth_gap (hs : O ⊆ square) (i j : ℕ) {p : Plane} (hp : projected p = 0)
    (hne : j ≠ i ∨ p ≠ 0) :
    depth O (P.c i) + depth O (P.c j) ≤ 1000 * dist (P.c i) (P.c j + p) ∧
    depth O (P.c j) - depth O (P.c i) ≤ dist (P.c i) (P.c j + p) := by
  by_cases h : p = 0
  · subst p
    rw [add_zero]
    have hsep := P.sep i j (Ne.symm (hne.resolve_right (not_not.mpr rfl)))
    unfold spaced at hsep
    have hd := depth_dist O (P.c j) (P.c i)
    rw [dist_comm] at hd
    constructor <;> linarith
  · have h₁ : depth O (P.c i) ≤ dist (P.c i) (P.c j + p) :=
      depth_le (not_mem_shifted hs (P.mem j) hp h)
    have hi : P.c i - p ∉ O := by
      rw [sub_eq_add_neg]
      exact not_mem_shifted hs (P.mem i) (by simp [hp]) (neg_ne_zero.mpr h)
    have h₂ := P.depth_shift j hi
    rw [dist_comm] at h₂
    have h₀ : 0 ≤ depth O (P.c i) := infDist_nonneg
    constructor <;> linarith [dist_nonneg (x := P.c i) (y := P.c j + p)]

private lemma height_gap (hs : O ⊆ square) (i j : ℕ) {p : Plane} (hp : projected p = 0)
    (hne : j ≠ i ∨ p ≠ 0) :
    P.height j - P.height i ≤ dist (P.c i) (P.c j + p)^2 / 100 := by
  obtain ⟨h₁, h₂⟩ := P.depth_gap hs i j hp hne
  have h₀ : 0 ≤ depth O (P.c i) + depth O (P.c j) :=
    add_nonneg infDist_nonneg infDist_nonneg
  have hm := (mul_le_mul_of_nonneg_right h₂ h₀).trans
    (mul_le_mul_of_nonneg_left h₁ dist_nonneg)
  unfold height
  linarith only [hm]

def tangent (i : ℕ) (x y : Plane) : ℝ :=
  P.bowl i y + (-(3/2:ℝ)) * cap x 0 y

private lemma tangent_lower (i : ℕ) (x y : Plane) :
    P.height i + dist y (P.c i)^2 / 8 - 5 * dist x (P.c i)^2 ≤ P.tangent i x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle y x (P.c i)) 2
  unfold tangent bowl cap
  nlinarith only [h, sq_nonneg (dist y x - 5 * dist x (P.c i)), sq_nonneg (dist x (P.c i))]

private lemma tangent_other (hs : O ⊆ square) (i j : ℕ) {x p : Plane}
    (hx : dist x (P.c i) < depth O (P.c i) / 100000)
    (hp : projected p = 0) (hne : j ≠ i ∨ p ≠ 0) (y : Plane) :
    cap (P.c j + p) (P.height j) y ≤ P.tangent i x y := by
  have ht := P.tangent_lower i x y
  have hg := P.height_gap hs i j hp hne
  have hj : 0 ≤ depth O (P.c j) := infDist_nonneg
  have hr : dist x (P.c i) ≤ dist (P.c i) (P.c j + p) / 100 :=
    by linarith only [hx, hj, (P.depth_gap hs i j hp hne).1]
  have hr' := pow_le_pow_left₀ dist_nonneg hr 2
  have hd := dist_sq_split dist_nonneg (le_refl (dist (P.c i) (P.c j + p))) y
  unfold cap
  linarith only [ht, hg, hr', hd, sq_nonneg (dist y (P.c j + p)),
    sq_nonneg (dist (P.c i) (P.c j + p))]

lemma tangent_major (ho : IsOpen O) (hs : O ⊆ square) (i : ℕ) {x : Plane}
    (hx : dist x (P.c i) < depth O (P.c i) / 100000) : P.obstacle ≤ P.tangent i x := by
  intro y
  rcases P.support ho hs y with he | ⟨j, p, hp, he⟩
  · rw [he]
    apply le_trans _ (P.tangent_lower i x y)
    have hr := pow_le_pow_left₀ dist_nonneg hx.le 2
    unfold height
    linarith only [hr, sq_nonneg (depth O (P.c i)), sq_nonneg (dist y (P.c i))]
  rw [he]
  by_cases hne : j ≠ i ∨ p ≠ 0
  · exact P.tangent_other hs i j hx hp hne y
  push Not at hne
  obtain ⟨rfl, rfl⟩ := hne
  unfold tangent bowl cap
  rw [add_zero]
  linarith [sq_nonneg (dist y x)]

lemma contact_ball (ho : IsOpen O) (hs : O ⊆ square) (u : P.Solution) (i : ℕ) :
    ball (P.c i) (depth O (P.c i) / 100000) ⊆ {x | u.v x = P.bowl i x} := by
  intro x hx
  change u.v x = P.bowl i x
  refine le_antisymm (le_of_tendsto' (u.conv x) ?_) ((P.bowl_major ho hs i x).trans (u.major x))
  intro n
  have he := (u.sol n).compare _ (P.tangent_major ho hs i (mem_ball.mp hx)) (by
    intro z
    unfold tangent bowl
    rw [lap_linear, lap_cap, lap_cap]
    linarith [sq_nonneg (u.h n)]) x
  simpa [tangent, show cap x 0 x = 0 by simp [cap]] using he

end Milton.P7.Packing
