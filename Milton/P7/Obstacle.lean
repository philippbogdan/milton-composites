import Milton.P7.Difference

/-!
Taking the mesh to zero by a countable dense set and compactness. The
coarse-scale second-difference estimate separates contacts of distinct caps.
-/

noncomputable section
namespace Milton.P7

open Filter Set Metric
open scoped Topology

private lemma approx_dist_lt {B ε : ℝ} (hb : 0 ≤ B) {f : Plane → ℝ}
    (hf : Semi f) (hfB : ∀ x, |f x| ≤ B) {x y : Plane}
    (h : dist x y < ε / (2 * B + 1)) : dist (f x) (f y) < ε :=
  (hf.dist_bound hfB x y).trans_lt ((lt_div_iff₀' (by positivity : 0 < 2 * B + 1)).mp h)

lemma compact_semi {f : ℕ → Plane → ℝ} {B : ℝ}
    (hsemi : ∀ n, Semi (f n)) (hbound : ∀ n x, |f n x| ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : Plane → ℝ), StrictMono φ ∧
      (∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (v x))) ∧
      (∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (f ∘ φ) v atTop K) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound 0 0)
  let d := TopologicalSpace.denseSeq Plane
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Plane
  have compact : IsCompact {u : ℕ → ℝ | ∀ i, u i ∈ Icc (-B) B} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨u, _, φ, hφ, hu⟩ := compact.tendsto_subseq
    (x := fun n i => f n (d i)) (fun n i => abs_le.mp (hbound n (d i)))
  have hc (x : Plane) : CauchySeq (fun n => f (φ n) x) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨i, hi⟩ := hd.exists_dist_lt x (by positivity : 0 < ε/3/(2*B+1))
    have hc' : CauchySeq (fun n => f (φ n) (d i)) := (tendsto_pi_nhds.mp hu i).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc' (ε/3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have L (m) := approx_dist_lt hB (hsemi (φ m)) (hbound (φ m)) hi
    have h := hN m hm n hn
    have R := L n
    rw [dist_comm] at R
    refine (dist_triangle4 _ (f (φ m) (d i)) (f (φ n) (d i)) _).trans_lt ?_
    linarith only [h, L m, R]
  choose v hv using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hs : Semi v := Semi.limit (f := f ∘ φ) (fun n => hsemi (φ n)) hv
  have hb (x) : |v x| ≤ B := le_of_tendsto' (hv x).abs fun n => hbound (φ n) x
  refine ⟨φ, v, hφ, hv, fun K hK => Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨A, _, hA, hcover⟩ := hK.finite_cover_balls (by positivity : 0 < ε/3/(2*B+1))
  have ht : ∀ᶠ n in atTop, ∀ x ∈ A, dist (f (φ n) x) (v x) < ε/3 :=
    hA.eventually_all.mpr fun x _ => Metric.tendsto_nhds.mp (hv x) _ (by positivity)
  filter_upwards [ht] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hxy' := Metric.mem_ball.mp hxy
  have L := approx_dist_lt hB hs hb hxy'
  have R := approx_dist_lt hB (hsemi (φ n)) (hbound (φ n)) hxy'
  rw [dist_comm] at R
  have middle := hn y hy
  rw [dist_comm] at middle
  refine (dist_triangle4 _ (v y) (f (φ n) y) _).trans_lt ?_
  dsimp
  linarith only [L, R, middle]

/-- One chosen sequence of obstacle solutions and its locally uniform limit. -/
structure Obstacle (ψ : Plane → ℝ) (c : ℝ) where
  B : ℝ
  f : ℕ → Plane → ℝ
  h : ℕ → ℝ
  v : Plane → ℝ
  pos : ∀ n, 0 < h n
  zero : Tendsto h atTop (𝓝 0)
  sol : ∀ n, DiscreteSolution ψ c (h n) (f n)
  bound : ∀ n x, |f n x| ≤ B
  conv : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (v x))
  uniform : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn f v atTop K
  upper : ∀ x i k, second (dyadic k • dir i) v x ≤ (c+1) * dyadic k ^ 2

theorem obstacle_nonempty {ψ : Plane → ℝ} {c B : ℝ} (hs : Semi ψ)
    (hp : PeriodicOnPlane ψ) (hb : ∀ x, |ψ x| ≤ B) (hc : 0 ≤ c) :
    Nonempty (Obstacle ψ c) := by
  choose f hf hB using fun n => discrete_solution hs hp hb hc (dyadic n)
  obtain ⟨φ, v, hφ, hv, hu⟩ := compact_semi (fun n => (hf n).semi) hB
  refine ⟨⟨B, f ∘ φ, dyadic ∘ φ, v, fun n => dyadic_pos _, tendsto_dyadic.comp hφ.tendsto_atTop,
    fun n => hf _, fun n => hB _, hv, hu, ?_⟩⟩
  intro x i k
  unfold second
  apply le_of_tendsto (((hv _).add (hv _)).sub ((hv x).const_mul 2))
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
  exact second_coarser hn ((hf _).coord_ub i) x

namespace Obstacle

variable {ψ : Plane → ℝ} {c : ℝ} (u : Obstacle ψ c)

lemma semi : Semi u.v := Semi.limit (fun n => (u.sol n).semi) u.conv

lemma bounded (x : Plane) : |u.v x| ≤ u.B :=
  le_of_tendsto' (u.conv x).abs fun n => u.bound n x

lemma continuous : Continuous u.v := u.semi.continuous u.bounded

lemma continuous_f (n) : Continuous (u.f n) := (u.sol n).semi.continuous (u.bound n)

lemma major : ψ ≤ u.v := fun x =>
  ge_of_tendsto' (u.conv x) fun n => (u.sol n).major x

lemma periodic : PeriodicOnPlane u.v := by
  intro p hp x
  apply tendsto_nhds_unique (u.conv (x+p))
  exact (u.conv x).congr fun n => ((u.sol n).periodic p hp x).symm

lemma separated {p q x : Plane} {a b : ℝ} (hp : cap p a ≤ ψ) (hq : cap q b ≤ ψ)
    (ep : u.v x = cap p a x) (eq : u.v x = cap q b x) : p = q :=
  cap_unique (hp.trans u.major) (hq.trans u.major) ep eq (u.upper x)

lemma free {x : Plane} (hx : ψ x < u.v x) :
    ∀ᶠ n in atTop, lap (u.h n) (u.f n) x = c * (u.h n)^2 :=
  ((u.conv x).eventually (lt_mem_nhds hx)).mono fun n hn => (u.sol n).free x hn

end Obstacle
end Milton.P7
