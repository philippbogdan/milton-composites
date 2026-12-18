import Milton.P9.ChamberPaths

/-!
The component of the unobstructed collar containing the corner is
open and contains every port. The tangential path construction works
for all dimensions at least three and for any finite list of offsets.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set Collar

namespace Collar

variable {d : ℕ} {U V : Set (X d)} {x y : X d}

theorem join_component (hx : x ∈ U) (hv : IsPreconnected V) (hi : V ⊆ U)
    (h : y ∈ connectedComponentIn U x) (hy : y ∈ V) :
    V ⊆ connectedComponentIn U x := by
  have hc : IsPreconnected (connectedComponentIn U x ∪ V) :=
    isPreconnected_connectedComponentIn.union y h hy hv
  exact (subset_union_right (s := connectedComponentIn U x)).trans
    (hc.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx))
      (union_subset (connectedComponentIn_subset U x) hi))

theorem open_component (ho : IsOpen U) (hx : x ∈ U) :
    IsOpen (connectedComponentIn U x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho y (connectedComponentIn_subset U x hy)
  exact ⟨r,hr,join_component hx (convex_ball y r).isPreconnected hsub hy
    (Metric.mem_ball_self hr)⟩

theorem along_component (hx : x ∈ U) {z : X d} (h : segment ℝ z y ⊆ U)
    (hy : y ∈ connectedComponentIn U x) :
    z ∈ connectedComponentIn U x :=
  join_component hx (convex_segment z y).isPreconnected h hy (right_mem_segment _ _ _)
    (left_mem_segment _ _ _)

end Collar

theorem chamber_exists {d M : ℕ} (hd : 3 ≤ d) (hM : 4 ≤ M)
    {ι : Type} [Fintype ι] (t s : Fin d → Fin d)
    (ht : ∀ i, t i ≠ i) (hs : ∀ i, s i ≠ i) (hst : ∀ i, s i ≠ t i)
    (u : ι → ℝ) (hu : ∀ j, |u j| ≤ 1/8)
    {w ρ : ℝ} (hw : 0 < w) (hw' : w < 1/64)
    (hr : 0 < ρ) (hr' : ρ < 1/32)
    (hsep : ∀ j k, j ≠ k → 4*ρ < |u j - u k|) :
    ∃ U, Chamber t s u w ρ M U := by
  have A : Layout t s u w ρ M := ⟨hd,hM,ht,hs,hst,hu,hw,hw',hr,hr',hsep⟩
  let i : Fin d := ⟨0,by omega⟩
  let V := free t u w ρ M
  have hv : tip d M ∈ V := A.far_corner (ht i) A.box_tip rfl rfl
  let U := connectedComponentIn V (tip d M)
  have hc : tip d M ∈ U := mem_connectedComponentIn hv
  have hi : U ⊆ V := connectedComponentIn_subset _ _
  refine ⟨U,open_component open_free hv,⟨⟨_,hc⟩,isPreconnected_connectedComponentIn⟩,
    fun _ hx => (hi hx).1,hc,?_,?_,A.separate,A.fit,A.leg⟩
  · intro j
    obtain ⟨a,b,h₁,h₂,h₃⟩ := A.access j
    exact along_component hv h₁ (along_component hv h₂ (along_component hv h₃ hc))
  · intro j
    exact disjoint_left.mpr fun _ hx hy => (hi hx).2 (mem_iUnion.mpr ⟨j,hy⟩)

end Milton.P9
