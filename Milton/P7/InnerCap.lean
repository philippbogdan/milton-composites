import Milton.P7.Net
import Milton.P7.OuterCap

/-!
Choose small downward quadratic caps at the separated centers. Their positive
parts cover the filled body and vanish outside it. The periodic obstacle is
their maximum with zero.
-/

noncomputable section
namespace Milton.P7.Packing

open Set Metric Filter
open scoped Topology

variable {O : Set Plane} (P : Packing O)

def height (i : ℕ) := depth O (P.c i)^2 / 100000

def bowl (i : ℕ) := cap (P.c i) (P.height i)

def envelope (x : Plane) : ℝ := max 0 (⨆ i, P.bowl i x)

def obstacle (x : Plane) : ℝ := P.envelope (reprPt (projected x))

lemma envelope_nonneg (x : Plane) : 0 ≤ P.envelope x := le_max_left _ _

lemma obstacle_nonneg (x : Plane) : 0 ≤ P.obstacle x := P.envelope_nonneg _

lemma periodic : PeriodicOnPlane P.obstacle := by
  intro p hp x
  simp [obstacle, hp]

lemma envelope_eq {x : Plane} (hx : x ∈ tile) : P.obstacle x = P.envelope x := by
  rw [obstacle, reprPt_projected hx]

lemma height_pos (ho : IsOpen O) (hs : O ⊆ square) (i : ℕ) : 0 < P.height i :=
  div_pos (sq_pos_of_pos (depth_pos ho hs (P.mem i))) (by norm_num)

lemma bowl_bound (hs : O ⊆ square) (i : ℕ) (x : Plane) : P.bowl i x ≤ 1 := by
  have h₀ : 0 ≤ depth O (P.c i) := infDist_nonneg
  have h₂ := depth_bound hs (P.mem i)
  unfold bowl height cap
  nlinarith [sq_nonneg (dist x (P.c i))]

lemma obstacle_bounds (hs : O ⊆ square) (x : Plane) : |P.obstacle x| ≤ 1 := by
  rw [abs_of_nonneg (P.obstacle_nonneg x)]
  exact max_le zero_le_one (ciSup_le fun i => P.bowl_bound hs i _)

lemma bowl_envelope (hs : O ⊆ square) (i : ℕ) : P.bowl i ≤ P.envelope := by
  intro x
  have hb : BddAbove (Set.range fun j => P.bowl j x) :=
    ⟨1, by rintro _ ⟨j,rfl⟩; exact P.bowl_bound hs j x⟩
  exact (le_ciSup hb i).trans (le_max_right _ _)

lemma bowl_region {i : ℕ} {x : Plane} (h : 0 ≤ P.bowl i x) :
    x ∈ closedBall (P.c i) (depth O (P.c i) / 2) := by
  rw [mem_closedBall]
  have h₀ : 0 ≤ depth O (P.c i) := infDist_nonneg
  unfold bowl height cap at h
  nlinarith [dist_nonneg (x := x) (y := P.c i)]

lemma bowl_inside (ho : IsOpen O) (hs : O ⊆ square) {i : ℕ} {x : Plane}
    (h : 0 ≤ P.bowl i x) : x ∈ O :=
  depth_ball (depth_pos ho hs (P.mem i)) (P.bowl_region h)

lemma envelope_exterior (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∉ O) :
    P.envelope x = 0 := by
  apply max_eq_left
  apply ciSup_le
  intro i
  exact le_of_not_ge fun h => hx (P.bowl_inside ho hs h)

lemma positive_piece (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∈ O) :
    ∃ i, 0 < P.bowl i x := by
  obtain ⟨i, hi⟩ := P.cover x hx
  refine ⟨i, ?_⟩
  unfold bowl height cap
  have h := depth_pos ho hs (P.mem i)
  have hsq := pow_lt_pow_left₀ hi dist_nonneg (by norm_num : (2:ℕ) ≠ 0)
  linarith [sq_pos_of_pos h]

lemma envelope_attained (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∈ O) :
    ∃ i, 0 < P.bowl i x ∧ P.envelope x = P.bowl i x := by
  obtain ⟨k, hk⟩ := P.positive_piece ho hs hx
  have hfin := P.finite_at ho hs hx
  have hk' : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr (P.bowl_region hk.le)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image hfin.toFinset (fun j => P.bowl j x) ⟨k, hk'⟩
  have hpos : 0 < P.bowl i x := hk.trans_le (hi _ hk')
  refine ⟨i, hpos, le_antisymm (max_le hpos.le (ciSup_le ?_)) (P.bowl_envelope hs i x)⟩
  intro j
  rcases le_total 0 (P.bowl j x) with hp | hn
  · exact hi j (hfin.mem_toFinset.mpr (P.bowl_region hp))
  · exact hn.trans hpos.le

lemma translated_major (ho : IsOpen O) (hs : O ⊆ square)
    (i : ℕ) {p : Plane} (hp : projected p = 0) :
    cap (P.c i + p) (P.height i) ≤ P.obstacle := by
  intro x
  have e : cap (P.c i + p) (P.height i) x = P.bowl i (x-p) := by
    unfold bowl cap
    rw [dist_sub_eq_dist_add_left]
  rw [e]
  rcases le_total 0 (P.bowl i (x-p)) with h | h
  · have hxt := square_tile (hs (P.bowl_inside ho hs h))
    have he : P.obstacle x = P.envelope (x-p) := by
      rw [← P.envelope_eq hxt]
      simp [obstacle, hp]
    rw [he]
    exact P.bowl_envelope hs i _
  · exact h.trans (P.obstacle_nonneg _)

lemma bowl_major (ho : IsOpen O) (hs : O ⊆ square) (i : ℕ) :
    P.bowl i ≤ P.obstacle := by
  simpa only [add_zero, bowl] using P.translated_major ho hs i projected_zero

lemma support (ho : IsOpen O) (hs : O ⊆ square) (x : Plane) :
    P.obstacle x = 0 ∨
      ∃ (i : ℕ) (p : Plane), projected p = 0 ∧ P.obstacle x = cap (P.c i + p) (P.height i) x := by
  let y := reprPt (projected x)
  by_cases h : y ∈ O
  · obtain ⟨i, _, hi⟩ := P.envelope_attained ho hs h
    refine Or.inr ⟨i, x-y, by simp [y], ?_⟩
    change P.envelope y = _
    rw [hi]
    unfold bowl cap
    rw [← dist_sub_eq_dist_add_left, sub_sub_cancel]
  · exact Or.inl (P.envelope_exterior ho hs h)

lemma obstacle_semi (ho : IsOpen O) (hs : O ⊆ square) : Semi P.obstacle := by
  apply semi_of_support
  intro x
  rcases P.support ho hs x with h | ⟨i, p, hp, h⟩
  · exact ⟨fun _ => 0, semi_const 0, P.obstacle_nonneg, h.symm⟩
  · exact ⟨_, semi_cap _ _, P.translated_major ho hs i hp, h.symm⟩

abbrev Solution := Obstacle P.obstacle (30/17)

lemma solution_nonempty (ho : IsOpen O) (hs : O ⊆ square) : Nonempty P.Solution :=
  obstacle_nonempty (P.obstacle_semi ho hs) P.periodic (P.obstacle_bounds hs) (by norm_num)

end Milton.P7.Packing
