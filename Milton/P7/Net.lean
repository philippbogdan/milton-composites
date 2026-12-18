import Milton.P7.Projection

/-! A maximal separated family of centers with spacing proportional to
distance from the exterior. It covers the open set at a slightly larger
radius, and it is locally finite there. -/

noncomputable section
namespace Milton.P7

open Metric Set Filter
open scoped Topology

def depth (O : Set Plane) (x : Plane) := infDist x Oᶜ

lemma depth_dist (O : Set Plane) (x y : Plane) :
    depth O x ≤ depth O y + dist x y :=
  infDist_le_infDist_add_dist

lemma depth_le {O : Set Plane} {x y : Plane} (hy : y ∉ O) : depth O x ≤ dist x y :=
  infDist_le_dist_of_mem (show y ∈ Oᶜ from hy)

lemma outside_dir {O : Set Plane} (hs : O ⊆ square) : dir 0 ∉ O := by
  intro h
  have hx := (hs h 0).2
  simp at hx
  norm_num at hx

lemma depth_pos {O : Set Plane} (ho : IsOpen O) (hs : O ⊆ square)
    {x : Plane} (hx : x ∈ O) : 0 < depth O x := by
  apply (infDist_pos_iff_notMem_closure (show Oᶜ.Nonempty from ⟨dir 0, outside_dir hs⟩)).mp
  rwa [ho.isClosed_compl.closure_eq, notMem_compl_iff]

lemma depth_bound {O : Set Plane} (hs : O ⊆ square) {x : Plane} (hx : x ∈ O) :
    depth O x ≤ 2 := by
  apply (depth_le (outside_dir hs)).trans
  rw [dist_eq_norm]
  apply (norm_sub_le _ _).trans
  rw [norm_dir]
  linarith [tile_norm_le (square_tile (hs hx))]

lemma depth_ball {O : Set Plane} {x : Plane} (hd : 0 < depth O x) :
    closedBall x (depth O x / 2) ⊆ O :=
  (closedBall_subset_ball (by linarith : depth O x/2 < depth O x)).trans
    ball_infDist_compl_subset

/-- Distances between centers are at least the sum of the two small radii. -/
def spaced (O : Set Plane) (x y : Plane) : Prop :=
  (depth O x + depth O y)/1000 ≤ dist x y

lemma maximal_net (O : Set Plane) :
    ∃ S : Set Plane, S ⊆ O ∧ S.Pairwise (spaced O) ∧
      ∀ x ∈ O, x ∉ S → ∃ y ∈ S, dist x y < (depth O x + depth O y)/1000 := by
  let P := {S : Set Plane | S ⊆ O ∧ S.Pairwise (spaced O)}
  obtain ⟨S, hS, hmax⟩ := zorn_subset P (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨sUnion_subset fun A hA => (hC hA).1, ?_⟩,
      fun _ hA => subset_sUnion_of_mem hA⟩
    exact (pairwise_sUnion hchain.directedOn).mpr fun _ hA => (hC hA).2)
  refine ⟨S, hS.1, hS.2, ?_⟩
  intro x hx hxs
  by_contra! he
  have hi : insert x S ∈ P := by
    refine ⟨insert_subset hx hS.1, pairwise_insert.mpr ⟨hS.2, ?_⟩⟩
    intro y hy _
    refine ⟨he y hy, ?_⟩
    unfold spaced
    rw [add_comm, dist_comm]
    exact he y hy
  exact hxs (hmax hi (subset_insert _ _) (mem_insert _ _))

lemma net_cover {O S : Set Plane} (ho : IsOpen O) (hs : O ⊆ square) (hSO : S ⊆ O)
    (hcov : ∀ x ∈ O, x ∉ S → ∃ y ∈ S, dist x y < (depth O x + depth O y)/1000) :
    ∀ x ∈ O, ∃ y ∈ S, dist x y < depth O y / 250 := by
  intro x hx
  by_cases he : x ∈ S
  · refine ⟨x, he, ?_⟩
    rw [dist_self]
    exact div_pos (depth_pos ho hs hx) (by norm_num)
  obtain ⟨y, hy, hxy⟩ := hcov x hx he
  exact ⟨y, hy, by linarith [depth_dist O x y, depth_pos ho hs (hSO hy)]⟩

lemma net_countable {O S : Set Plane} (ho : IsOpen O) (hs : O ⊆ square) (hSO : S ⊆ O)
    (hsep : S.Pairwise (spaced O)) : S.Countable := by
  let B := fun x => ball x (depth O x / 1000)
  have hd : S.PairwiseDisjoint B := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hsp := hsep hx hy hne
    unfold spaced at hsp
    have hz₁ := mem_ball.mp hz
    have hz₂ := mem_ball.mp hz'
    linarith [dist_triangle_left x y z]
  exact hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (div_pos (depth_pos ho hs (hSO hx)) (by norm_num))⟩)

lemma net_infinite {O S : Set Plane} (ho : IsOpen O) (hs : O ⊆ square) (hne : O.Nonempty)
    (hSO : S ⊆ O) (hcov : ∀ x ∈ O, ∃ y ∈ S, dist x y < depth O y / 250) :
    S.Infinite := by
  intro hf
  let B := fun x => closedBall x (depth O x / 2)
  have he : O = ⋃ y ∈ S, B y := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hcov x hx
      exact mem_iUnion₂.mpr ⟨y, hy, mem_closedBall.mpr
        (by linarith [depth_pos ho hs (hSO hy)])⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      exact depth_ball (depth_pos ho hs (hSO hy)) hxy
  have hc : IsClosed O := he.symm ▸ hf.isClosed_biUnion (f := B) fun _ _ => isClosed_closedBall
  have hall := IsClopen.eq_univ (show IsClopen O from ⟨hc, ho⟩) hne
  exact outside_dir hs (by rw [hall]; exact mem_univ _)

structure Packing (O : Set Plane) where
  c : ℕ → Plane
  mem : ∀ i, c i ∈ O
  sep : ∀ i j, i ≠ j → spaced O (c i) (c j)
  cover : ∀ x ∈ O, ∃ i, dist x (c i) < depth O (c i) / 250

theorem packing_nonempty {O : Set Plane} (ho : IsOpen O) (hs : O ⊆ square)
    (hne : O.Nonempty) : Nonempty (Packing O) := by
  obtain ⟨S, hsub, hsep, hcover⟩ := maximal_net O
  have hc := net_cover ho hs hsub hcover
  let := (net_countable ho hs hsub hsep).toEncodable
  let := (net_infinite ho hs hne hsub hc).to_subtype
  let := Denumerable.ofEncodableOfInfinite S
  let e := (Denumerable.eqv S).symm
  refine ⟨⟨fun i => e i, fun i => hsub (e i).property, ?_, ?_⟩⟩
  · intro i j h
    exact hsep (e i).property (e j).property (fun he => h (e.injective (Subtype.ext he)))
  · intro x hx
    obtain ⟨y, hy, he⟩ := hc x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨i, by simpa [hi] using he⟩

namespace Packing
variable {O : Set Plane} (P : Packing O)

/-- Every region a positive distance from the exterior contains just
finitely many centers. -/
lemma finite_deep (hs : O ⊆ square) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ depth O (P.c i)}.Finite := by
  have hb := tile_bounded.isCompact_closure
  obtain ⟨A, _, ha, hcover⟩ := hb.finite_cover_balls (by positivity : 0 < ε / 2000)
  let hits := fun x => {i | ε ≤ depth O (P.c i) ∧ dist (P.c i) x < ε / 2000}
  have hsub : {i | ε ≤ depth O (P.c i)} ⊆ ⋃ x ∈ A, hits x := by
    intro i hi
    obtain ⟨x, hx, hix⟩ := mem_iUnion₂.mp (hcover (subset_closure (square_tile (hs (P.mem i)))))
    exact mem_iUnion₂.mpr ⟨x, hx, hi, mem_ball.mp hix⟩
  apply Set.Finite.subset _ hsub
  apply ha.biUnion
  intro x _
  apply Set.Subsingleton.finite
  rintro i ⟨hi, hi'⟩ j ⟨hj, hj'⟩
  by_contra hne
  have hsep := P.sep i j hne
  unfold spaced at hsep
  linarith [dist_triangle_right (P.c i) (P.c j) x]

/-- Local finiteness holds even for the closed half-depth balls.
Active regions and contacts will both be contained in those balls. -/
lemma finite_near (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∈ O) :
    {i | ¬Disjoint (ball x (depth O x / 4))
      (closedBall (P.c i) (depth O (P.c i) / 2))}.Finite := by
  apply (P.finite_deep hs (half_pos (depth_pos ho hs hx))).subset
  intro i hi
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hi
  have hdist := dist_triangle x y (P.c i)
  rw [dist_comm x y] at hdist
  exact show depth O x / 2 ≤ depth O (P.c i) by
    linarith [mem_ball.mp hy, mem_closedBall.mp hy', depth_dist O x (P.c i)]

lemma finite_at (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∈ O) :
    {i | x ∈ closedBall (P.c i) (depth O (P.c i) / 2)}.Finite := by
  apply (P.finite_near ho hs hx).subset
  intro i hi
  exact Set.not_disjoint_iff.mpr ⟨x, mem_ball_self (by
    have h := depth_pos ho hs hx
    positivity), hi⟩

end Packing
end Milton.P7
