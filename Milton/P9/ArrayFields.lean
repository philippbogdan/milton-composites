import Milton.P9.Services

/-!
# Recovering a generator from the compact pieces

The central and crossing stresses are periodized on their own patches.
The crossing stress avoids the core altogether. On every bar its value
reduces to just the axial pressure of one local sweep, or to zero.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff
variable {d M : ℕ} {κ ι : Type} [Fintype ι] {A Z : Set (X d)} {L : Lattice d}
  {w B C : ℝ} {p : ℝ → ℝ} {W : κ × ι → Window d}

theorem compact_sum_tsupport {E : Type} [NormedAddCommGroup E] {g : ι → X d → E} :
    tsupport (fun x => ∑ j, g j x) ⊆ ⋃ j, tsupport (g j) := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra he
  exact hx (Finset.sum_eq_zero fun j _ =>
    image_eq_zero_of_notMem_tsupport (fun hj => he (mem_iUnion.mpr ⟨j,hj⟩)))

namespace WindowArray
variable (h : WindowArray L M w B A Z W)
  {k : κ} {S : V d} {σ u : Field d} {F : X d → X d} {y : ι → Field d}
  (hs : NetworkStress L M w B Z (fun j => W (k,j)) p C S σ F y u)
include h hs

theorem joint :
    ∃ g f, Joint L (baseShift d w) S σ (fun x => (∑ j, y j x) + u x) g f := by
  have hy : ContDiff ℝ ∞ (fun x => ∑ j, y j x) :=
    ContDiff.sum fun j _ => (hs.carries j).smooth
  obtain ⟨g,f,hg,hf,hg',hf',ht,hc,hn,hflux⟩ := hs.central.loads
  refine ⟨g,f,hs.central.smooth,hy.add hs.extra,hs.central.inside.trans h.bulk_inside,
    ?_,hg,hf,hg',hf',ht,hc,fun x => ?_,hflux⟩
  · refine (tsupport_add (fun x => ∑ j, y j x) u).trans
      (union_subset ?_ (hs.support.trans h.extra_inside))
    exact compact_sum_tsupport.trans (iUnion_subset fun j =>
      (hs.carries j).inside.trans (h.inside _))
  · rw [divStress_add hy hs.extra,divStress_sum (fun j => (hs.carries j).smooth),
      hs.div,hn]

theorem network_zero {x : X d} (hx : x ∈ core d M w) :
    lift L (baseShift d w) (fun x => (∑ j, y j x) + u x) x = 0 := by
  obtain ⟨n,hn⟩ := shifted_rep L (baseShift d w) x
  let t := x + L (fun i => ↑(n i))
  have ht : t ∈ orbit L (core d M w) :=
    (orbit_per L _ n x).mpr (subset_orbit _ _ hx)
  have he (j) : y j t = 0 := image_eq_zero_of_notMem_tsupport fun hj =>
    h.core_clear _ _ ((hs.carries j).inside hj) ht
  have hu : u t = 0 := image_eq_zero_of_notMem_tsupport fun hu =>
    h.extra_core _ (hs.support hu) ht
  rw [lift,← hn]
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero (s := Finset.univ) (fun j _ => he j)) hu).trans
    (zero_add _)

theorem supported (x : X d)
    (hx : lift L 0 σ x + lift L (baseShift d w) (fun x => (∑ j, y j x) + u x) x ≠ 0) :
    x ∈ orbit L A ∨ ∃ j, inBar L (arrayBar W j) x := by
  by_cases hz : lift L 0 σ x = 0
  · rw [hz,zero_add,lift] at hx
    obtain ⟨n,hn⟩ := shifted_rep L (baseShift d w) x
    rw [← hn] at hx
    let t := x + L (fun i => ↑(n i))
    by_cases hu : u t = 0
    · have he : ∃ j, y j t ≠ 0 := by
        by_contra! he
        exact hx (by change (∑ j, y j t) + u t = 0; simp [hu,he])
      obtain ⟨j,hj⟩ := he
      rcases (hs.carries j).onSolid _ hj with ha|⟨s,ha⟩
      · exact Or.inl ⟨n,h.base _ ha⟩
      · exact Or.inr ⟨((k,j),s),n,ha⟩
    · exact Or.inl ⟨n,h.extra_base (hs.support (subset_tsupport _ hu))⟩
  · obtain ⟨n,hn⟩ := shifted_rep L 0 x
    apply Or.inl
    refine ⟨n,h.bulk_base (hs.central.inside (subset_tsupport _ ?_))⟩
    rw [hn]
    exact hz

theorem bar_field (hc : 0 ≤ C) :
    ∃ z : Field d, BarField L A (core d M w) (arrayBar W) p (C+(C+C)) S z := by
  let τ : Field d := fun x => (∑ j, y j x) + u x
  obtain ⟨g,f,hj⟩ := h.joint hs
  obtain ⟨hsm,hp,hm,hd⟩ := hj.stress
  refine ⟨fun x => lift L 0 σ x + lift L (baseShift d w) τ x,
    hsm,hp,hm,hd,?_,?_,h.supported hs,?_⟩
  · intro x hx
    have h₀ : x ∈ shifted L 0 := by rw [shifted_zero]; exact h.bulk_inside (h.core_inside hx)
    rw [lift_eq σ h₀,hs.central.center x hx,show lift L _ τ x = 0 from h.network_zero hs hx,
      add_zero]
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (hs.center_bound _)
      ((norm_add_le _ _).trans (add_le_add (h.sum_bound hs hc _) (hs.extra_bound _))))
  · intro j
    obtain ⟨t,ht,hax⟩ := h.axial_sum hs hc j
    refine ⟨t,by linarith,fun z hz => ?_⟩
    have hx : (arrayBar W j).point z ∈ (arrayBar W j).region := ⟨z,hz,rfl⟩
    have he : lift L 0 σ ((arrayBar W j).point z) = 0 :=
      lift_zero_of_notMem ((subset_tsupport _).trans hs.central.inside) (h.bars_clear j _ hx)
    rw [he,zero_add,lift_eq τ (h.bar_stay _ hx)]
    exact hax z hz

end WindowArray
end Milton.P9
