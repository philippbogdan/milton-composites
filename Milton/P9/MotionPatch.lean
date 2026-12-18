import Milton.P9.PeriodLift
import Milton.Common.SmoothCutoff

/-! Simultaneous smooth periodic extension of local prescriptions.
The family parameter may be infinite. At each step the support of every
new correction lies in one common compact set disjoint from the old
pieces. This yields a neighborhood of agreement independent of the
motion parameter, without choosing a basis of motions. -/

noncomputable section
namespace Milton.P9.Motion
open Milton.Elastic Milton.P8 Filter Set Topology
open scoped ContDiff

variable {d : ℕ} {ι M : Type}

def Compatible (L : Lattice d) (K : ι → Set (X d)) (f : M → ι → X d → X d) : Prop :=
  ∀ i j, ∀ x ∈ K i, ∀ n : Fin d → ℤ, x + L (fun k => ↑(n k)) ∈ K j →
    ∀ y m, f m j (y + L (fun k => ↑(n k))) = f m i y

structure Agrees (L : Lattice d) (K : ι → Set (X d)) (f : M → ι → X d → X d)
    (s : Finset ι) (w : M → X d → X d) : Prop where
  smooth : ∀ m, ContDiff ℝ ∞ (w m)
  per : ∀ m, periodic L (w m)
  near : ∀ i ∈ s, ∀ x ∈ K i, ∀ᶠ y in 𝓝 x, ∀ m, w m y = f m i y

variable {L : Lattice d} {K : ι → Set (X d)} {f : M → ι → X d → X d}

theorem extend [DecidableEq ι] (a : ι → X d)
    (hc : ∀ i, IsCompact (K i)) (ha : ∀ i, K i ⊆ shifted L (a i))
    (hf : ∀ m i, ContDiff ℝ ∞ (f m i)) (ho : Compatible L K f)
    (i : ι) {s : Finset ι} {w : M → X d → X d} (hw : Agrees L K f s w) :
    ∃ w', Agrees L K f (insert i s) w' := by
  let D := ⋃ j : ↥s, orbit L (K j)
  have hD : IsClosed D := isClosed_iUnion_of_finite fun j => orbit_closed (ha j) (hc j)
  let W := interior {z | ∀ m, w m z = f m i z}
  have hW : IsOpen W := isOpen_interior
  have hsub : K i ⊆ shifted L (a i) ∩ (Dᶜ ∪ W) := by
    intro x hx
    refine ⟨ha i hx,?_⟩
    by_cases h : x ∈ D
    · right
      obtain ⟨j,n,hn⟩ := mem_iUnion.mp h
      let t := L (fun k => ↑(n k))
      have ht : Continuous (fun y : X d => y + t) := continuous_id.add continuous_const
      apply mem_interior_iff_mem_nhds.mpr
      have hnear := hw.near j j.property _ hn
      filter_upwards [(ht.tendsto x).eventually hnear] with y hy
      intro m
      exact ((hw.per m n y).symm.trans (hy m)).trans (ho i j x hx n hn y m)
    · exact Or.inl h
  obtain ⟨ζ,hζ,hcompact,hsup,_,heq⟩ := Milton.smooth_cutoff (hc i)
    ((shifted_open L _).inter (hD.isOpen_compl.union hW)) hsub
  let N := tsupport ζ ∩ Wᶜ
  have hN : IsClosed N := (isClosed_tsupport ζ).inter hW.isClosed_compl
  have hNc : IsCompact N := hcompact.of_isClosed_subset hN inter_subset_left
  have hNa : N ⊆ shifted L (a i) := fun _ h => (hsup h.1).1
  have hNd : N ⊆ Dᶜ := fun _ h => (hsup h.1).2.resolve_right h.2
  let g := fun m z => ζ z • (f m i z - w m z)
  have hg (m : M) : tsupport (g m) ⊆ N := by
    refine closure_minimal ?_ hN
    intro z hz
    refine ⟨subset_tsupport ζ (fun h => hz (by simp [g,h])),?_⟩
    intro h
    have ht : ∀ m, w m z = f m i z := interior_subset h
    exact hz (by simp [g,ht m])
  let v := fun m => lift L (a i) (g m)
  have hv (m : M) : ContDiff ℝ ∞ (v m) :=
    lift_smooth (hζ.smul ((hf m i).sub (hw.smooth m))) ((hg m).trans hNa)
  have hv' (m : M) : tsupport (v m) ⊆ orbit L N :=
    (lift_support ((hg m).trans hNa)).trans (orbit_mono (hg m))
  refine ⟨fun m z => w m z + v m z,fun m => (hw.smooth m).add (hv m),
    fun m n x => congrArg₂ (·+·) (hw.per m n x) (lift_periodic _ _ _ n x),?_⟩
  intro j hj x hx
  rcases Finset.mem_insert.mp hj with rfl | hj
  · filter_upwards [(shifted_open L _).mem_nhds (ha _ hx),heq _ hx] with y hy he
    intro m
    simp only [v,lift_eq _ hy,g,he,one_smul,add_sub_cancel]
  · have hno : x ∉ orbit L N := by
      rintro ⟨n,hn⟩
      apply hNd hn
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,(orbit_per L (K j) n x).mpr (subset_orbit L _ hx)⟩
    filter_upwards [(orbit_closed hNa hNc).isOpen_compl.mem_nhds hno,hw.near j hj x hx]
      with y hy he
    intro m
    have hz := image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (v m) from
      fun h => hy (hv' m h))
    rw [hz,add_zero,he m]

theorem charts (a : ι → X d)
    (hc : ∀ i, IsCompact (K i)) (ha : ∀ i, K i ⊆ shifted L (a i))
    (hf : ∀ m i, ContDiff ℝ ∞ (f m i)) (ho : Compatible L K f) (s : Finset ι) :
    ∃ w, Agrees L K f s w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,fun _ => contDiff_const,fun _ _ _ => rfl,by simp⟩
  | insert i s _ ih =>
    obtain ⟨_,h⟩ := ih
    exact extend a hc ha hf ho i h

theorem prescribe [Fintype ι] (hc : ∀ i, IsCompact (K i))
    (hf : ∀ m i, ContDiff ℝ ∞ (f m i)) (ho : Compatible L K f) :
    ∃ w, Agrees L K f Finset.univ w := by
  classical
  let a := fun x : X d => x - L (fun _ => 1/2)
  have ha (x : X d) : x ∈ shifted L (a x) := by
    change x - (x - L (fun _ => 1/2)) ∈ openPeriod L
    rw [sub_sub_cancel]
    exact ⟨_,mem_openCube.mpr (fun _ => by norm_num),rfl⟩
  choose U hU hmem hsub using fun x => normal_exists_closure_subset
    (isClosed_singleton (x := x)) (shifted_open L (a x)) (singleton_subset_iff.mpr (ha x))
  have hcov : (⋃ i, K i) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hmem x rfl⟩
  obtain ⟨t,ht⟩ := (isCompact_iUnion hc).elim_finite_subcover U hU hcov
  let T := fun ij : ι × ↥t => K ij.1 ∩ closure (U ij.2)
  let b := fun ij : ι × ↥t => a ij.2
  let g := fun m (ij : ι × ↥t) => f m ij.1
  have hc' (ij) : IsCompact (T ij) := (hc ij.1).inter_right isClosed_closure
  have ha' (ij) : T ij ⊆ shifted L (b ij) := inter_subset_right.trans (hsub _)
  have ho' : Compatible L T g :=
    fun i j x hx n hn => ho i.1 j.1 x hx.1 n hn.1
  obtain ⟨w,hw⟩ := charts b hc' ha' (fun m ij => hf m ij.1) ho' Finset.univ
  refine ⟨w,hw.smooth,hw.per,?_⟩
  intro i _ x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht (mem_iUnion.mpr ⟨i,hx⟩))
  exact hw.near (i,⟨y,hy⟩) (Finset.mem_univ _) x ⟨hx,subset_closure hxy⟩

end Milton.P9.Motion
