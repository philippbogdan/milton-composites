import Milton.P8.MoveAE
import Milton.P8.Localize
import Milton.P8.CubicalFacts

/-! A finite-parameter family of corrections on a single box.
The cutoff agrees with the original on a compact neighborhood of the
insert, so the old and the new correction both have prescribed values
on the entire new hole. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology Set
variable {d : ℕ} {c : Cell d} {p : Phase} {α : Type} [MetricSpace α]
  {q : α → Patch c.lattice} {K U : Set (X d)} {z : Field d}

theorem matching_family (a : α)
    (hb : Continuous (fun x => (q x).base)) (hs : Continuous (fun x => (q x).side))
    (hi : K ⊆ openCube d) (hcut : Cuts c p (q a) K) (hz : primal c p 0 z) :
    ∃ v : α → Full c, Continuous v ∧ ∀ x, Matches c p (q a) (q x) K z (v x) := by
  obtain ⟨u,hu,g,hg,C,he,ht,ha,hc⟩ := hcut.series hz
  let f (n : ℕ) (x : α) := (hg n).atPatch (q x)
  have hf : ∀ n, Continuous (f n) := fun n => (hg n).continuous_atPatch hb hs
  have hC : Summable (fun n : ℕ => C * ((1/2:ℝ)^n)) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
  have hbound (n x) : ‖f n x‖ ≤ C * ((1/2:ℝ)^n) := hc _ _
  let v (x : α) := ∑' n, f n x
  have hv : Continuous v := continuous_tsum hf hC hbound
  refine ⟨v,hv,fun x => ?_⟩
  have hn : Summable (fun n => f n x) :=
    Summable.of_norm_bounded hC (fun n => hbound n x)
  rw [← he]
  exact series_matches hi hu hg ht ha hn.hasSum.tendsto_sum_nat

theorem compact_core (hu : Cubical U) :
    ∃ K : Set (X d), IsCompact K ∧ K ⊆ openCube d ∧ U ⊆ interior K := by
  obtain ⟨V,hV,hUV,hsub⟩ := normal_exists_closure_subset hu.isCompact.isClosed
    (isOpen_openCube d) hu.subset_openCube
  have hc := (isCompact_closedCube d).of_isClosed_subset isClosed_closure
    (hsub.trans (openCube_subset d))
  exact ⟨closure V,hc,hsub,hUV.trans (interior_maximal subset_closure hV)⟩

theorem core_overlap (a : α)
    (hb : Continuous (fun x => (q x).base)) (hs : Continuous (fun x => (q x).side))
    (hc : IsCompact U) (hi : U ⊆ interior K) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ U, (q a).coord ((q b).place x) ∈ K := by
  let F (u : α × X d) := (q a).coord ((q u.1).place u.2)
  have hf : Continuous F := (q a).continuous_coord.comp
    ((hb.comp continuous_fst).add ((hs.comp continuous_fst).smul continuous_snd))
  have hsub : ({a} : Set α) ×ˢ U ⊆ F ⁻¹' interior K := by
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    change y = a at hy
    subst y
    simpa [F] using hi hx
  obtain ⟨A,B,ho,_,ha,hb',hAB⟩ := generalized_tube_lemma isCompact_singleton hc
    (isOpen_interior.preimage hf) hsub
  filter_upwards [ho.mem_nhds (ha (mem_singleton a))] with y hy
  exact fun x hx => interior_subset (hAB (show (y,x) ∈ A ×ˢ B from ⟨hy,hb' hx⟩))

structure Moves (c : Cell d) (p : Phase) (q : α → Patch c.lattice) (U : Set (X d))
    (a : α) (z : Field d) (v : α → Full c) : Prop where
  cont : Continuous v
  compatible : ∀ x, Rep c p 0 (v x)
  outside : ∀ x, ∀ᵐ y ∂c.avg, y ∉ (q x).region → v x y = 0
  values : ∀ᶠ x in 𝓝 a, ∀ᵐ y ∂c.avg, y ∈ (q x).holes U →
    y ∈ (q x).region ∧ y ∈ (q a).region ∧
      v x y = z ((q a).place ((q x).coord y)) ∧ v a y = z y

theorem move (a : α)
    (hb : Continuous (fun x => (q x).base)) (hs : Continuous (fun x => (q x).side))
    (hu : Cubical U) (hz : primal c p 0 z) :
    ∃ v : α → Full c, Moves c p q U a z v := by
  obtain ⟨K,hc,hi,hUK⟩ := compact_core hu
  obtain ⟨v,hv,hm⟩ := matching_family a hb hs hi (cuts p (q a) hc hi) hz
  refine ⟨v,hv,fun x => (hm x).compatible,fun x => (hm x).outside,?_⟩
  filter_upwards [core_overlap a hb hs hu.isCompact hUK] with x hx
  filter_upwards [(hm x).core,(hm a).core,ae_mem_openPeriod c.lattice] with y hn ho hy
  intro h
  have hU := ((q x).holes_mem_iff hy hu.subset_openCube).mp h
  have hk := hx _ hU
  rw [Patch.place_coord] at hk
  exact ⟨(q x).mem_region.mpr (hu.subset_openCube hU),(q a).mem_region.mpr (hi hk),
    hn (interior_subset (hUK hU)),by rw [ho hk,Patch.place_coord]⟩

end Milton.P8.Transport
