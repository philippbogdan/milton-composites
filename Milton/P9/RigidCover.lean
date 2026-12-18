import Milton.P8.CubicalBoundary
import Milton.P9.Orbit
import Milton.P9.BarGeometry

/-! A regular periodic rigid body can be chosen inside any open region
of zero strain. We only need to keep a compact list of required points
in one period, and remove the open cores reserved for joint insertion. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ} {L : Lattice d} {U : Set (X d)}

private theorem at_patch (L : Lattice d) (hu : IsOpen U) {x : X d} (hx : x ∈ U) :
    ∃ (a : X d) (q : Patch L),
      x-a ∈ q.region ∧ ∀ y ∈ closedPatch q, y+a ∈ U := by
  let m : X d := fun _ => 1/2
  let o := L m
  let a := x-o
  have hm : m ∈ openCube d := mem_openCube.mpr (fun _ => by norm_num [m])
  have ho : o ∈ openPeriod L := ⟨m,hm,rfl⟩
  let V := openPeriod L ∩ (fun y => y+a) ⁻¹' U
  have hv : IsOpen V := (isOpen_openPeriod L).inter
    (hu.preimage (continuous_id.add continuous_const))
  have he : o+a = x := by unfold a; abel
  have hv' : o ∈ V := ⟨ho,by change o+a ∈ U; rwa [he]⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hv')
  have hplace (u : X d) (h : u ∈ closedCube d) : o-r • m+r • u ∈ V := by
    apply hsub
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (b := r/2) ?_ (by linarith)
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have h₀ : 0 ≤ u i := h.1 i
    have h₁ : u i ≤ 1 := h.2 i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,m,Real.dist_eq,abs_le]
    constructor <;> nlinarith
  let q : Patch L := ⟨o-r • m,r,hr,fun y hy => (hplace y hy).1⟩
  refine ⟨a,q,⟨m,hm,?_⟩,?_⟩
  · change o-r • m + r • m = x-(x-o)
    abel
  · rintro _ ⟨y,hy,rfl⟩
    exact (hplace y hy).2

private theorem translate_finite (hd : dimOK d) (a : X d) (q : Patch L) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier ((fun y => y+a) '' closedPatch q)) < ⊤ := by
  let f (y : X d) := y+a
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [f]
  have hm : 0 ≤ (d:ℝ)-1 := by
    have h1 : 1 ≤ d := by unfold dimOK at hd; omega
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  have hs : frontier (f '' closedPatch q) ⊆ f '' frontier (closedPatch q) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := ((isCompact_closedPatch q).image hl.continuous).isClosed.frontier_subset hz
    refine ⟨y,⟨subset_closure hy,fun h => hz.2 ?_⟩,rfl⟩
    have ho : IsOpenMap f := isOpenMap_add_right a
    exact interior_maximal (image_mono interior_subset) (ho _ isOpen_interior)
      (show f y ∈ f '' interior (closedPatch q) from ⟨y,h,rfl⟩)
  apply lt_of_le_of_lt (measure_mono hs)
  apply lt_of_le_of_lt (hl.hausdorffMeasure_image_le hm _)
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hm ENNReal.coe_ne_top)
    (frontier_patch_finite hd q)

private theorem compact_cover {A : Set (X d)} (ha : IsCompact A) (hu : IsOpen U)
    (hp : periodic L (fun x => x ∈ U)) (hs : A ⊆ U) :
    ∃ V : Set (X d), IsClosed V ∧ periodic L (fun x => x ∈ V) ∧ A ⊆ V ∧ V ⊆ U ∧
      (dimOK d → Measure.hausdorffMeasure ((d:ℝ)-1) (frontier V ∩ periodBox L) < ⊤) := by
  let P (S : Set (X d)) := ∃ V : Set (X d),
    IsClosed V ∧ periodic L (fun x => x ∈ V) ∧ S ⊆ V ∧ V ⊆ U ∧
      (dimOK d → Measure.hausdorffMeasure ((d:ℝ)-1) (frontier V ∩ periodBox L) < ⊤)
  apply ha.induction_on (p := P)
  · exact ⟨∅,isClosed_empty,fun _ _ => rfl,Subset.rfl,empty_subset _,by simp⟩
  · rintro s t hst ⟨V,hV,hp,hsub,hu',hb⟩
    exact ⟨V,hV,hp,hst.trans hsub,hu',hb⟩
  · rintro s t ⟨V,hV,hpv,hsv,hvu,hv⟩ ⟨W,hW,hpw,htw,hwu,hw⟩
    refine ⟨V ∪ W,hV.union hW,?_,union_subset_union hsv htw,union_subset hvu hwu,
      fun hd => ?_⟩
    · intro n x
      simp only [mem_union,hpv n x,hpw n x]
    · apply lt_of_le_of_lt _ (measure_union_lt_top (hv hd) (hw hd))
      apply measure_mono
      rw [← union_inter_distrib_right]
      exact inter_subset_inter ((frontier_union_subset V W).trans
        (union_subset_union inter_subset_left inter_subset_right)) Subset.rfl
  · intro x hx
    obtain ⟨a,q,hxq,hq⟩ := at_patch L hu (hs hx)
    let S := (fun y => y+a) '' closedPatch q
    have hc : IsCompact S := (isCompact_closedPatch q).image
      (continuous_id.add continuous_const)
    have ht : S ⊆ shifted L a := by
      rintro _ ⟨y,hy,rfl⟩
      change y+a-a ∈ openPeriod L
      rw [add_sub_cancel_right]
      exact closedPatch_subset q hy
    refine ⟨S,mem_nhdsWithin_of_mem_nhds ?_,orbit L S,
      orbit_closed ht hc,orbit_per L S,subset_orbit L _,?_,
      fun hd => orbit_finite hd ht hc (translate_finite hd a q)⟩
    · filter_upwards [((continuous_id.sub continuous_const).tendsto x).eventually
        (q.isOpen_region.mem_nhds hxq)] with y hy
      exact ⟨y-a,region_subset_closedPatch q hy,sub_add_cancel y a⟩
    · rintro y ⟨n,z,hz,he⟩
      have h : y + L (fun i => ↑(n i)) ∈ U := he ▸ hq z hz
      exact (hp n y).mp h

theorem rigid_cover {ι : Type} [Fintype ι] {L : Lattice d} {a : X d}
    (q : ι → Bar d) (hstay : ∀ j, (q j).region ⊆ shifted L a)
    {A U : Set (X d)} (ha : IsCompact A) (hu : IsOpen U)
    (hp : periodic L (fun x => x ∈ U)) (hs : A ⊆ U) :
    ∃ c : Cell d, c.lattice = L ∧ (dimOK d → finiteInterface c) ∧
      c.solid ⊆ U ∧
      (∀ j, ∀ z ∈ interior (barBox d), (q j).point z ∉ c.solid) ∧
      ∀ x ∈ A, (∀ j, x ∉ orbit L (interior (q j).region)) → x ∈ c.solid := by
  obtain ⟨V,hV,hv,ha',hvu,hvf⟩ := compact_cover ha hu hp hs
  let W := ⋃ j, orbit L (interior (q j).region)
  let D := ⋃ j, orbit L (q j).region
  have hw : IsOpen W := isOpen_iUnion fun _ => orbit_open isOpen_interior
  have hd : IsClosed D := isClosed_iUnion_of_finite fun j =>
    orbit_closed (hstay j) (q j).compact
  have hwd : W ⊆ D := by
    intro x hx
    obtain ⟨j,n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j,n,interior_subset hn⟩
  have hc : IsClosed (V \ W) := hV.sdiff hw
  have hr : periodic L (fun x => x ∈ V \ W) := by
    intro n x
    have hh (j) := orbit_per L (interior (q j).region) n x
    simp only [Set.mem_sdiff,hv n x,W,mem_iUnion,hh]
  let c : Cell d := ⟨L,V \ W,hc.measurableSet.nullMeasurableSet,hr⟩
  refine ⟨c,rfl,?_,fun _ h => hvu h.1,?_,?_⟩
  · intro hdim
    refine ⟨hc,?_⟩
    let S (j : ι) := orbit L (frontier (q j).region) ∩ periodBox L
    have hsf (j : ι) : Measure.hausdorffMeasure ((d:ℝ)-1) (S j) < ⊤ := by
      have hsub := (q j).compact.isClosed.frontier_subset
      exact orbit_measure hdim (hsub.trans (hstay j))
        ((q j).compact.of_isClosed_subset isClosed_frontier hsub)
        (Bar.frontier_finite hdim (q j))
    apply lt_of_le_of_lt _ (measure_union_lt_top (hvf hdim) (finite_iUnion S hsf))
    apply measure_mono
    rintro x ⟨hx,hb⟩
    have hx' := hc.frontier_subset hx
    by_cases h : x ∈ interior V
    · right
      have hxd : x ∈ D := by
        by_contra hn
        have hg : IsOpen (interior V \ D) := isOpen_interior.sdiff hd
        have hs : interior V \ D ⊆ V \ W := fun _ hh =>
          ⟨interior_subset hh.1,fun hw => hh.2 (hwd hw)⟩
        exact hx.2 (interior_maximal hs hg ⟨h,hn⟩)
      obtain ⟨j,n,hn⟩ := mem_iUnion.mp hxd
      exact mem_iUnion.mpr ⟨j,⟨n,subset_closure hn,
        fun hu => hx'.2 (mem_iUnion.mpr ⟨j,n,hu⟩)⟩,hb⟩
    · exact Or.inl ⟨⟨subset_closure hx'.1,h⟩,hb⟩
  · intro j z hz hx
    exact hx.2 (mem_iUnion.mpr ⟨j,subset_orbit L _ ((q j).point_interior hz)⟩)
  · intro x hx hn
    exact ⟨ha' hx,fun h => (mem_iUnion.mp h).elim fun j hj => hn j hj⟩

end Milton.P9
