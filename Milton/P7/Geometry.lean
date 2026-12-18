import Milton.P7.Outer
import Milton.P7.Barriers

/-!
The inner contact sets are disjoint closed convex cavities with interior.
The chosen sizes of the caps give local finiteness in the filled body.
Its remainder is the open free region of the second obstacle there.
-/

noncomputable section
namespace Milton.P7.Packing

open Set Filter Metric MeasureTheory
open scoped Topology

variable {O : Set Plane} (P : Packing O) (u : P.Solution)

def cavity (i : ℕ) := {x | u.v x = P.bowl i x}

def shell := O \ ⋃ i, P.cavity u i

lemma cavity_region (i : ℕ) :
    P.cavity u i ⊆ closedBall (P.c i) (depth O (P.c i)/2) := by
  intro x hx
  have he : u.v x = P.bowl i x := hx
  exact P.bowl_region (((P.obstacle_nonneg x).trans (u.major x)).trans_eq he)

lemma cavity_regular (ho : IsOpen O) (hs : O ⊆ square) (i : ℕ) :
    IsClosed (P.cavity u i) ∧ Convex ℝ (P.cavity u i) ∧
      (interior (P.cavity u i)).Nonempty ∧ P.cavity u i ⊆ O := by
  have hd := depth_pos ho hs (P.mem i)
  have hb : ball (P.c i) (depth O (P.c i) / 100000) ⊆ interior (P.cavity u i) :=
    interior_maximal (P.contact_ball ho hs u i) isOpen_ball
  exact ⟨isClosed_eq u.continuous (cap_continuous _ _),
    u.semi.contact ((P.bowl_major ho hs i).trans u.major),
    ⟨_, hb (mem_ball_self (by positivity))⟩, (P.cavity_region u i).trans (depth_ball hd)⟩

lemma cavity_disjoint (ho : IsOpen O) (hs : O ⊆ square) (i j : ℕ) (hne : i ≠ j) :
    Disjoint (P.cavity u i) (P.cavity u j) := by
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have he : P.c i = P.c j :=
    u.separated (P.bowl_major ho hs i) (P.bowl_major ho hs j) hi hj
  have hsep := P.sep i j hne
  unfold spaced at hsep
  rw [he, dist_self] at hsep
  linarith [depth_pos ho hs (P.mem j)]

lemma cavity_finite (ho : IsOpen O) (hs : O ⊆ square) (x : Plane) (hx : x ∈ O) :
    ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ {i | ¬Disjoint V (P.cavity u i)}.Finite := by
  have h := depth_pos ho hs hx
  refine ⟨ball x (depth O x / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  apply (P.finite_near ho hs hx).subset
  exact fun i hi hd => hi (Set.disjoint_of_subset_right (P.cavity_region u i) hd)

lemma shell_subset : P.shell u ⊆ O := fun _ h => h.1

lemma shell_eq (ho : IsOpen O) (hs : O ⊆ square) :
    P.shell u = O ∩ {x | P.obstacle x < u.v x} := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, lt_of_le_of_ne (u.major x) ?_⟩
    intro he
    obtain ⟨i, _, hi⟩ := P.envelope_attained ho hs hx
    have hi' := (P.envelope_eq (square_tile (hs hx))).trans hi
    exact hn (mem_iUnion.mpr ⟨i, he.symm.trans hi'⟩)
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, ?_⟩
    intro hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hn
    exact (not_lt.mpr ((show u.v x = P.bowl i x from hi).trans_le
      (P.bowl_major ho hs i x))) hlt

lemma shell_open (ho : IsOpen O) (hs : O ⊆ square) : IsOpen (P.shell u) := by
  rw [P.shell_eq u ho hs]
  exact ho.inter (isOpen_lt ((P.obstacle_semi ho hs).continuous (P.obstacle_bounds hs)) u.continuous)

lemma shell_free (ho : IsOpen O) (hs : O ⊆ square) {x : Plane} (hx : x ∈ P.shell u) :
    ∀ᶠ n in atTop, lap (u.h n) (u.f n) x = 30/17 * (u.h n)^2 := by
  rw [P.shell_eq u ho hs] at hx
  exact u.free hx.2

lemma cavity_iso (ho : IsOpen O) (hs : O ⊆ square) :
    ∀ᵐ x : Plane, x ∈ O → x ∉ P.shell u →
      ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x (-1) := by
  have ha : ∀ᵐ x : Plane, ∀ i, x ∉ frontier (P.cavity u i) :=
    ae_all_iff.mpr fun i => ae_off_frontier (P.cavity_regular u ho hs i).2.1
  filter_upwards [ha] with x hx
  intro hxO hxs
  have hk : x ∈ ⋃ i, P.cavity u i := by
    by_contra hh
    exact hxs ⟨hxO, hh⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hk
  have hin : x ∈ interior (P.cavity u i) := by
    by_contra h
    exact hx i ⟨subset_closure hi, h⟩
  exact u.contact (by norm_num) (P.bowl_major ho hs i) hin

lemma exterior_iso {U : Fin 2 → W} (h : Filled O U) :
    ∀ᵐ x : Plane, x ∈ tile → x ∉ O → ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x 0 := by
  let V := projected ⁻¹' (projected '' closure O)ᶜ
  have hV : IsOpen V :=
    (h.bounded.isCompact_closure.image projected_continuous).isClosed.isOpen_compl.preimage
      projected_continuous
  have he : ∀ᶠ n in atTop, EqOn (u.f n) (fun _ => 0) V := by
    apply Eventually.of_forall
    intro n y hy
    exact P.exterior_zero h.op h.subset_square u n
      (fun hyo => hy ((image_mono subset_closure) hyo))
  filter_upwards [ae_off_frontier h.convex] with x hx
  intro hxt hxo
  have hxc : x ∉ closure O := by
    intro hc
    exact hx ⟨hc, fun hi => hxo (interior_subset hi)⟩
  have hxV : x ∈ V := fun h' => hxc ((projected_mem_iff (h.inside.trans square_tile) hxt).mp h')
  exact coordIso.eventually u.zero (hV.mem_nhds hxV) he fun r => coordIso.zero r _

end Milton.P7.Packing
