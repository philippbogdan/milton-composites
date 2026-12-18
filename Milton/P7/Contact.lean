import Milton.P7.Obstacle

/-!
The discrete solution agrees exactly with the obstacle near any interior
contact of its limit. This gives all Hessian entries on such contacts, using
only a local maximum argument and elementary second differences.
-/

noncomputable section
namespace Milton.P7

open Set Filter Metric
open scoped Topology

lemma lap_linear (f g : Plane → ℝ) (h a : ℝ) (x : Plane) :
    lap h (fun y => f y + a * g y) x = lap h f x + a * lap h g x := by
  unfold lap second
  ring

lemma lap_sub (f g : Plane → ℝ) (h : ℝ) (x : Plane) :
    lap h (fun y => f y - g y) x = lap h f x - lap h g x := by
  unfold lap second
  ring

lemma iso_bound {m : Plane → ℝ} {x z : Plane} {R h : ℝ} (hm : IsMaxOn m (closedBall x R) z)
    (hh : 0 < h) (hz : dist z x + h ≤ R) : lap h m z ≤ 0 := by
  have he (i : Fin 2) : second (h • dir i) m z ≤ 0 := by
    have hp : m (z + h • dir i) ≤ m z := by
      apply hm
      rw [mem_closedBall]
      apply (dist_triangle _ z _).trans
      rw [dist_self_add_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_pos hh]
      linarith
    have hn : m (z - h • dir i) ≤ m z := by
      apply hm
      rw [mem_closedBall]
      apply (dist_triangle _ z _).trans
      rw [dist_self_sub_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_pos hh]
      linarith
    unfold second
    linarith
  exact add_nonpos (he 0) (he 1)

def coordIso (f : Plane → ℝ) (h : ℝ) (x : Plane) (a : ℝ) : Prop :=
  (∀ i, second (h • dir i) f x = a * h^2) ∧
    second (h • (dir 0 + dir 1)) f x = 2 * a * h^2

lemma coordIso.lap_eq {f : Plane → ℝ} {h : ℝ} {x : Plane} {a : ℝ}
    (hi : coordIso f h x a) : lap h f x = 2 * a * h^2 := by
  rw [lap, hi.1 0, hi.1 1]
  ring

lemma coordIso.zero (h : ℝ) (x : Plane) : coordIso (fun _ => 0) h x 0 := by
  simp [coordIso, second]

lemma coordIso.cap_iso (p : Plane) (r : ℝ) (h : ℝ) (x : Plane) :
    coordIso (cap p r) h x (-1) := by
  constructor
  · intro i
    rw [second_cap_dir]
    ring
  · rw [second_cap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_dir_add]
    ring

lemma coordIso.eventually {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {h : ℕ → ℝ}
    {x : Plane} {a : ℝ} {U : Set Plane} (hh : Tendsto h atTop (𝓝 0)) (hU : U ∈ 𝓝 x)
    (he : ∀ᶠ n in atTop, EqOn (f n) g U) (hg : ∀ r, coordIso g r x a) :
    ∀ᶠ n in atTop, coordIso (f n) (h n) x a := by
  have hs (v : Plane) : ∀ᶠ n in atTop, second (h n • v) (f n) x = second (h n • v) g x := by
    have hp : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
      simpa using (hh.smul_const v).const_add x
    have hm : Tendsto (fun n => x - h n • v) atTop (𝓝 x) := by
      simpa using (hh.smul_const v).const_sub x
    filter_upwards [he, hp.eventually hU, hm.eventually hU] with n hn h₁ h₂
    rw [second, hn h₁, hn h₂, hn (mem_of_mem_nhds hU)]
    rfl
  filter_upwards [eventually_all.mpr (fun i => hs (dir i)), hs (dir 0 + dir 1)] with n hi hd
  exact ⟨fun i => (hi i).trans ((hg (h n)).1 i), hd.trans (hg (h n)).2⟩

namespace Obstacle

variable {ψ : Plane → ℝ} {c : ℝ} (u : Obstacle ψ c)

/-- Uniformly inside a ball of contact, the discrete obstacle is eventually active. -/
lemma plateau {p x : Plane} {a : ℝ} (hc : 0 ≤ c) (hp : cap p a ≤ ψ)
    (hx : x ∈ interior {y | u.v y = cap p a y}) :
    ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (u.f n) (cap p a) U := by
  obtain ⟨R, hR, hcpt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨ball x (R/4), ball_mem_nhds _ (by positivity), ?_⟩
  have hK := isCompact_closedBall x R
  have hconv := Metric.tendstoUniformlyOn_iff.mp (u.uniform _ hK) (R^2/64) (by positivity)
  filter_upwards [hconv, u.zero.eventually (gt_mem_nhds (by positivity : 0 < R/4))]
    with n hdiff hh
  intro y hy
  have hyr := Metric.mem_ball.mp hy
  have hy' : y ∈ closedBall x R := mem_closedBall.mpr (by linarith)
  have hmin : cap p a y ≤ u.f n y := (hp y).trans ((u.sol n).major y)
  by_contra hne
  have hstrict := lt_of_le_of_ne hmin (Ne.symm hne)
  let m := fun z => u.f n z - cap p a z + (1/2:ℝ) * cap y 0 z
  have hm : Continuous m := ((u.continuous_f n).sub (cap_continuous p a)).add
    (continuous_const.mul (cap_continuous y 0))
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨y, hy'⟩ hm.continuousOn
  have hmy : 0 < m y := by
    dsimp only [m]
    rw [show cap y 0 y = 0 by simp [cap]]
    linarith
  have hmz : 0 < m z := hmy.trans_le (hmax hy')
  have hcap : u.v z = cap p a z := hcpt hz
  have herr := hdiff z hz
  rw [hcap, Real.dist_eq] at herr
  have hzc : u.f n z - cap p a z < R^2/64 := by linarith [(abs_lt.mp herr).1]
  have hpos : dist z y ^ 2 / 4 < u.f n z - cap p a z := by
    dsimp only [m] at hmz
    rw [show cap y 0 z = 0 - dist z y ^ 2 / 2 by rfl] at hmz
    linarith
  have hzdist : dist z y < R/4 := by
    nlinarith [dist_nonneg (x := z) (y := y)]
  have hzinside : dist z x + u.h n ≤ R := by linarith [dist_triangle z y x]
  have hfz : ψ z < u.f n z := by
    have hle : ψ z ≤ cap p a z := (u.major z).trans_eq hcap
    linarith [sq_nonneg (dist z y)]
  have hbad := iso_bound hmax (u.pos n) hzinside
  dsimp only [m] at hbad
  rw [lap_linear, lap_sub, (u.sol n).free z hfz, lap_cap, lap_cap] at hbad
  nlinarith [sq_pos_of_pos (u.pos n), mul_nonneg hc (sq_nonneg (u.h n))]

lemma contact {p x : Plane} {a : ℝ} (hc : 0 ≤ c) (hp : cap p a ≤ ψ)
    (hx : x ∈ interior {y | u.v y = cap p a y}) :
    ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x (-1) := by
  obtain ⟨U, hU, he⟩ := u.plateau hc hp hx
  exact coordIso.eventually u.zero hU he fun h => coordIso.cap_iso p a h x

end Obstacle
end Milton.P7
