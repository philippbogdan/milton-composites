import Milton.P9.NodeStress

/-!
# Closed material for one node

Outside the child slab, fill a plate of width strictly below the full
width of the box. In the open slide bands retain just the closed rods.
At the two ends of each band the plate is complete. The width may depend
on the pressure, while the number of faces does not depend on the width.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d N : ℕ} {i : Fin d} {p q g : ℝ → ℝ} {B C w : ℝ} {σ : Field d}
variable {u v : Fin N → ℝ}

theorem width {J : Set (X d)} (h : JointSet i J) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∀ x ∈ J, ∀ k ≠ i, |x k| ≤ w := by
  let S := ⋃ k : {j : Fin d // j ≠ i}, (fun x : X d => x k.val) '' J
  have hc : IsCompact J := isCompact_Icc.of_isClosed_subset h.closed h.inside
  have hs : IsCompact S :=
    isCompact_iUnion fun k => hc.image (continuous_apply k.val)
  have ht : S ⊆ Ioo (-1:ℝ) 1 := by
    intro t ht
    obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp ht
    exact abs_lt.mp (h.lateral x hx _ k.property)
  obtain ⟨w,hw,hw',hu⟩ := margin hs ht
  exact ⟨w,hw,hw',fun x hx k hk =>
    (abs_lt.mpr (hu (mem_iUnion.mpr ⟨⟨k,hk⟩,x,hx,rfl⟩))).le⟩

def sticks (u v : Fin N → ℝ) := ⋃ r, Icc (u r) (v r)

def mesh (i : Fin d) (u v : Fin N → ℝ) (w : ℝ) : Set (X d) :=
  {x | x ∈ barBox d ∧ radius d ≤ |x i| ∧ ∀ k ≠ i, |x k| ≤ w ∧
    (x i ∈ Ioo (start k) (stop k) → x k ∈ sticks u v)}

theorem mesh_closed : IsClosed (mesh i u v w) := by
  apply closure_subset_iff_isClosed.mp
  intro x hx
  have mem {T : Set (X d)} (hc : IsClosed T) (hs : mesh i u v w ⊆ T) : x ∈ T :=
    closure_minimal hs hc hx
  refine ⟨mem isClosed_Icc (fun _ h => h.1),mem (isClosed_le continuous_const
    (continuous_apply i).abs) (fun _ h => h.2.1),fun k hk => ?_⟩
  refine ⟨mem (isClosed_le (continuous_apply k).abs continuous_const)
    (fun _ h => (h.2.2 k hk).1),fun he => ?_⟩
  have hst : IsClosed (sticks u v) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have hT := mem (((isOpen_Ioo (a := start k) (b := stop k)).preimage
    (continuous_apply i)).isClosed_compl.union (hst.preimage (continuous_apply k))) (by
      intro y hy
      by_cases ht : y i ∈ Ioo (start k) (stop k)
      · exact Or.inr ((hy.2.2 k hk).2 ht)
      · exact Or.inl ht)
  exact hT.resolve_left (fun hn => hn he)

theorem mesh_shape (hw : w < 1) : JointSet i (mesh i u v w) :=
  ⟨mesh_closed,fun _ hx => hx.1,fun _ hx k hk => ((hx.2.2 k hk).1.trans_lt hw)⟩

theorem mesh_vanish (hp : Pressure B p) (hr : Rod N B q g u v)
    (hσ : Routed i p q σ C) (hw : ∀ x ∈ carrier i p σ, ∀ k ≠ i, |x k| ≤ w)
    {x : X d} (hx : x ∈ barBox d \ mesh i u v w) (hn : ∀ a : Child i, x ∉ box a) :
    background i p x + σ x = 0 := by
  by_contra he
  have hc : x ∈ carrier i p σ :=
    ⟨hx.1,subset_tsupport (fun y => background i p y + σ y) he⟩
  have hm : radius d ≤ |x i| := by
    by_contra! ht
    have hz : background i (children d p) x ≠ 0 := by rwa [← hσ.middle x ht.le]
    obtain ⟨a,ha⟩ := in_child hp.support ht.le hz
    exact hn a ha
  apply hx.2
  refine ⟨hx.1,hm,fun k hk => ⟨hw x hc k hk,fun ht => ?_⟩⟩
  obtain ⟨r,h⟩ := mem_iUnion.mp (hr.cover (hσ.rods hc hk ht))
  exact mem_iUnion.mpr ⟨r,Ioo_subset_Icc_self h⟩

theorem mesh_bend (i : Fin d) {A : ℝ} (hA : 0 < A) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ k, Slide (start k) (stop k) A (ψ k)) (hr : Rod N B q g u v)
    (w : ℝ) (z : X d) (hz : z i = 0) :
    ∃ f : X d → X d, ContDiff ℝ ∞ f ∧ (∀ x, x i ≤ -3/4 → f x = 0) ∧
      (∀ x, -1/2 ≤ x i → f x = z) ∧
      ∀ x ∈ mesh i u v w, ‖sym (jac f x)‖ ≤ d * ‖z‖ * A * ‖dyad i i‖ * (N:ℝ)⁻¹ := by
  refine bundle i hA hψ (fun k => (ticks k).1.trans (ticks k).2.1.le) (fun k => ?_)
    hr.smooth z hz _ (by positivity) ?_
  · linarith [(ticks k).2.2.2.1,(ticks k).2.2.2.2]
  · intro x hx k hk ht
    obtain ⟨r,h⟩ := mem_iUnion.mp ((hx.2.2 k hk).2 ht)
    exact hr.core r _ h

theorem mesh_interior {x : X d} (hx : x ∈ mesh i u v w)
    (hc : ∀ k, |x k| ≠ 1) (hm : |x i| ≠ radius d) (hl : ∀ k, |x k| ≠ w)
    (hb : ∀ k : Fin d, x i ≠ start k ∧ x i ≠ stop k)
    (hr : ∀ k r, x k ≠ u r ∧ x k ≠ v r) : x ∈ interior (mesh i u v w) := by
  have hc' : barBox d ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
    (in_cube fun k => abs_lt.mp ((abs_le.mpr ⟨hx.1.1 k,hx.1.2 k⟩).lt_of_ne (hc k)))
  have hm' : ∀ᶠ y in 𝓝 x, radius d < |y i| := (isOpen_lt continuous_const
    (continuous_apply i).abs).eventually_mem (hx.2.1.lt_of_ne hm.symm)
  have hk (k : Fin d) : ∀ᶠ y in 𝓝 x, k ≠ i → |y k| ≤ w ∧
      (y i ∈ Ioo (start k) (stop k) → y k ∈ sticks u v) := by
    by_cases h : k = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have he : ∀ᶠ y in 𝓝 x, |y k| < w := (isOpen_lt (continuous_apply k).abs
      continuous_const).eventually_mem ((hx.2.2 k h).1.lt_of_ne (hl k))
    by_cases ht : x i ∈ Ioo (start k) (stop k)
    · obtain ⟨r,ha,hz⟩ := mem_iUnion.mp ((hx.2.2 k h).2 ht)
      have hz' : ∀ᶠ y in 𝓝 x, y k ∈ Ioo (u r) (v r) :=
        (continuous_apply k).continuousAt.eventually (isOpen_Ioo.eventually_mem
          ⟨ha.lt_of_ne (hr k r).1.symm,hz.lt_of_ne (hr k r).2⟩)
      filter_upwards [he,hz'] with y hy hy' using
        fun _ => ⟨hy.le,fun _ => mem_iUnion.mpr ⟨r,Ioo_subset_Icc_self hy'⟩⟩
    by_cases ha : x i < start k
    · have h' : ∀ᶠ y in 𝓝 x, y i < start k :=
        (isOpen_lt (continuous_apply i) continuous_const).eventually_mem ha
      filter_upwards [he,h'] with y hy hy' using
        fun _ => ⟨hy.le,fun hz => (hy'.not_ge hz.1.le).elim⟩
    · have hz : stop k < x i := (le_of_not_gt fun hh =>
        ht ⟨(le_of_not_gt ha).lt_of_ne (hb k).1.symm,hh⟩).lt_of_ne (hb k).2.symm
      have h' : ∀ᶠ y in 𝓝 x, stop k < y i :=
        (continuous_apply i).continuousAt.eventually (lt_mem_nhds hz)
      filter_upwards [he,h'] with y hy hy' using
        fun _ => ⟨hy.le,fun h'' => (hy'.not_ge h''.2.le).elim⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc',hm',eventually_all.mpr hk] with y hy hy' hy'' using
    ⟨hy,hy'.le,hy''⟩

abbrev FaceIndex (N : ℕ) := Fin 8 ⊕ (Fin N × Bool)

def faceData (i k : Fin d) (u v : Fin N → ℝ) (w : ℝ) : FaceIndex N → Fin d × ℝ :=
  Sum.elim ![(k,1),(k,-1),(i,radius d),(i,-radius d),(k,w),(k,-w),(i,start k),(i,stop k)]
    (fun a => (k,if a.2 then v a.1 else u a.1))

theorem mesh_faces (hw : 0 ≤ w) :
    frontier (mesh i u v w) ⊆ ⋃ k : Fin d, ⋃ z : FaceIndex N,
      {x ∈ barBox d | x (faceData i k u v w z).1 = (faceData i k u v w z).2} := by
  intro x hx
  have hx' : x ∈ mesh i u v w := by rw [← mesh_closed.closure_eq]; exact hx.1
  by_contra hn
  have h (k : Fin d) (z : FaceIndex N) :
      x (faceData i k u v w z).1 ≠ (faceData i k u v w z).2 :=
    fun he => hn (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨z,hx'.1,he⟩⟩)
  apply hx.2
  refine mesh_interior hx' ?_ ?_ ?_ ?_ ?_
  · exact fun k he => ((abs_eq zero_le_one).mp he).elim (h k (.inl 0)) (h k (.inl 1))
  · exact fun he => ((abs_eq (size d).1.le).mp he).elim (h i (.inl 2)) (h i (.inl 3))
  · exact fun k he => ((abs_eq hw).mp he).elim (h k (.inl 4)) (h k (.inl 5))
  · exact fun k => ⟨h k (.inl 6),h k (.inl 7)⟩
  · exact fun k r => ⟨h k (.inr (r,false)),h k (.inr (r,true))⟩

end Milton.P9.Branch.Cell
