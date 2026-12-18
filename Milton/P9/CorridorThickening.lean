import Milton.P9.Ports

/-!
One open connected corridor around each compact connected network.
Closures remain mutually disjoint and stay in their designated open
sets, so all displacements can use the same protected geometry.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set Metric Filter Topology

variable {d : ℕ} {κ : Type} [Fintype κ]
variable {K G : κ → Set (X d)}

omit [Fintype κ] in
theorem connected_attach {S : Set (X d)} {F : κ → Set (X d)}
    (hS : IsConnected S) (hF : ∀ k, IsConnected (F k))
    (h : ∀ k, (S ∩ F k).Nonempty) : IsConnected (S ∪ ⋃ k, F k) := by
  obtain ⟨x,hx⟩ := hS.nonempty
  let U := S ∪ ⋃ k, F k
  have hxU : x ∈ U := Or.inl hx
  have hsub : S ⊆ connectedComponentIn U x :=
    hS.isPreconnected.subset_connectedComponentIn hx subset_union_left
  have he : U = connectedComponentIn U x := by
    apply Subset.antisymm _ (connectedComponentIn_subset U x)
    apply union_subset hsub
    apply iUnion_subset
    intro k
    obtain ⟨y,hy,hk⟩ := h k
    exact join_component hxU (hF k).isPreconnected
      ((subset_iUnion F k).trans subset_union_right) (hsub hy) hk
  change IsConnected U
  rw [he]
  exact ⟨⟨x,mem_connectedComponentIn hxU⟩,isPreconnected_connectedComponentIn⟩

theorem thicken (hc : ∀ k, IsCompact (K k)) (hn : ∀ k, IsConnected (K k))
    (hd : Pairwise fun k l => Disjoint (K k) (K l))
    (ho : ∀ k, IsOpen (G k)) (hi : ∀ k, K k ⊆ G k)
    {B : Set (X d)} (hB : IsCompact B) (hb : ∀ k, G k ⊆ B) :
    ∃ V : κ → Set (X d), (∀ k, K k ⊆ V k ∧ IsOpen (V k) ∧
      IsConnected (V k) ∧ IsCompact (closure (V k)) ∧ closure (V k) ⊆ G k) ∧
      Pairwise fun k l => Disjoint (closure (V k)) (closure (V l)) := by
  classical
  let O := fun k => G k \ ⋃ l : {l // l ≠ k}, K l.val
  have hopen (k) : IsOpen (O k) :=
    (ho k).sdiff (isClosed_iUnion_of_finite fun l => (hc l.val).isClosed)
  have hin (k) : K k ⊆ O k := by
    intro x hx
    refine ⟨hi k hx,?_⟩
    intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hd l.property.symm) hx hl
  have he (k) : ∀ᶠ r in 𝓝[>] (0:ℝ), thickening (4*r) (K k) ⊆ O k := by
    obtain ⟨a,ha,hs⟩ := (hc k).exists_thickening_subset_open (hopen k) (hin k)
    have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), r < a/4 :=
      (eventually_lt_nhds (show (0:ℝ) < a/4 by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl] with r hr x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    exact hs (mem_thickening_iff.mpr ⟨y,hy,hxy.trans (by linarith)⟩)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hs⟩ := (hp.and (eventually_all.mpr he)).exists
  choose x hx using fun k => (hn k).nonempty
  let V := fun k => connectedComponentIn (thickening r (K k)) (x k)
  have hi' (k) : K k ⊆ thickening r (K k) :=
    fun z hz => mem_thickening_iff.mpr ⟨z,hz,by rwa [dist_self]⟩
  have hv (k) : K k ⊆ V k := (hn k).isPreconnected.subset_connectedComponentIn (hx k) (hi' k)
  have near (k) (y) (hy : y ∈ closure (V k)) :
      ∃ z ∈ K k, dist y z < 2*r := by
    obtain ⟨a,ha,hya⟩ := Metric.mem_closure_iff.mp hy r hr
    obtain ⟨z,hz,haz⟩ := mem_thickening_iff.mp
      (connectedComponentIn_subset _ _ (show a ∈ V k from ha))
    exact ⟨z,hz,(dist_triangle y a z).trans_lt (by linarith)⟩
  refine ⟨V,?_,?_⟩
  · intro k
    have hk : closure (V k) ⊆ G k := by
      intro y hy
      obtain ⟨z,hz,h⟩ := near k y hy
      exact (hs k (mem_thickening_iff.mpr ⟨z,hz,by linarith⟩)).1
    exact ⟨hv k,open_component isOpen_thickening (hi' k (hx k)),
      ⟨⟨_,hv k (hx k)⟩,isPreconnected_connectedComponentIn⟩,
      hB.of_isClosed_subset isClosed_closure (hk.trans (hb k)),hk⟩
  · intro k l hkl
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,h⟩ := near k y hy
    obtain ⟨z',hz',h'⟩ := near l y hy'
    have hzz : dist z' z < 4*r := (dist_triangle z' y z).trans_lt (by
      rw [dist_comm z' y]; linarith)
    exact (hs k (mem_thickening_iff.mpr ⟨z,hz,hzz⟩)).2 (mem_iUnion.mpr ⟨⟨l,hkl.symm⟩,hz'⟩)

end Milton.P9.Collar
