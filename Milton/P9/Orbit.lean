import Milton.P9.Trials
import Milton.Common.PeriodicPrimitive
import Milton.P8.CubicalBoundary

/-! Periodic copies of a compact set. In a closed period there are only
finitely many contributing translates. The argument applies to supports
and to boundaries even when we shift the period. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ENNReal NNReal
variable {d : ℕ} {L : Lattice d} {a x : X d} {S : Set (X d)}

def orbit (L : Lattice d) (S : Set (X d)) : Set (X d) :=
  {x | ∃ n : Fin d → ℤ, x + L (fun i => ↑(n i)) ∈ S}

theorem subset_orbit (L : Lattice d) (S : Set (X d)) : S ⊆ orbit L S := by
  intro y hy
  refine ⟨0,?_⟩
  have h : (fun i : Fin d => (↑((0 : Fin d → ℤ) i) : ℝ)) = 0 := by ext; simp
  rwa [h,map_zero,add_zero]

theorem orbit_mono {T : Set (X d)} (h : S ⊆ T) : orbit L S ⊆ orbit L T := by
  rintro _ ⟨n,hn⟩
  exact ⟨n,h hn⟩

theorem orbit_per (L : Lattice d) (S : Set (X d)) : periodic L (fun x => x ∈ orbit L S) := by
  intro n x
  apply propext
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    simpa only [add_assoc, ← map_add, Pi.add_apply, Int.cast_add,
      show (fun i => (↑(n i) + ↑(m i) : ℝ)) =
        (fun i => (n i : ℝ)) + (fun i => (m i : ℝ)) from rfl] using hm
  · rintro ⟨m,hm⟩
    refine ⟨m-n,?_⟩
    have e : (fun i => (↑((m-n) i) : ℝ)) = (fun i => (m i : ℝ)) - (fun i => (n i : ℝ)) := by
      ext i
      simp
    rw [e,map_sub]
    simpa [add_sub_assoc,add_comm,add_left_comm] using hm

theorem orbit_open (ho : IsOpen S) : IsOpen (orbit L S) := by
  rw [show orbit L S = ⋃ n : Fin d → ℤ, (fun x => x + L (fun i => (n i : ℝ))) ⁻¹' S by
    ext x
    rw [mem_iUnion]
    rfl]
  exact isOpen_iUnion fun _ => ho.preimage (continuous_id.add continuous_const)

theorem shifted_rep (L : Lattice d) (a x : X d) :
    ∃ n : Fin d → ℤ, x + L (fun i => ↑(n i)) = a + wrap L (x-a) := by
  obtain ⟨n,hn⟩ := wrap_translate L (x-a)
  exact ⟨n, by rw [← hn, ← add_assoc,add_sub_cancel]⟩

theorem shifted_rep_eq {n : Fin d → ℤ} (hx : x + L (fun i => ↑(n i)) ∈ shifted L a) :
    a + wrap L (x-a) = x + L (fun i => ↑(n i)) := by
  have h : (x-a) + L (fun i => ↑(n i)) ∈ openPeriod L := by
    rwa [sub_add_eq_add_sub]
  rw [← wrap_add L n,wrap_eq_self h,← add_assoc,add_sub_cancel]

theorem orbit_iff (hs : S ⊆ shifted L a) :
    x ∈ orbit L S ↔ a + wrap L (x-a) ∈ S := by
  constructor
  · rintro ⟨n,hn⟩
    exact (shifted_rep_eq (hs hn)).symm ▸ hn
  · intro hx
    obtain ⟨n,hn⟩ := shifted_rep L a x
    exact ⟨n,by rwa [hn]⟩

theorem orbit_closed (hs : S ⊆ shifted L a) (hc : IsCompact S) : IsClosed (orbit L S) := by
  let K := (fun y => y - a) '' S
  have hk : IsCompact K := hc.image (continuous_id.sub continuous_const)
  have hp : K ⊆ openPeriod L := by
    rintro _ ⟨y,hy,rfl⟩
    exact hs hy
  have he : orbit L S = (fun x => x - a) ⁻¹' (wrap L ⁻¹' K) := by
    ext x
    rw [orbit_iff hs, mem_preimage,mem_preimage]
    constructor
    · exact fun h => ⟨_,h,add_sub_cancel_left _ _⟩
    · rintro ⟨y,hy,he⟩
      rw [← he,add_sub_cancel]
      exact hy
  rw [he]
  exact (isClosed_wrap hk hp).preimage (continuous_id.sub continuous_const)

theorem finite_image {s : Set (X d)} {b : ℝ} {f : X d → X d} {C : ℝ≥0}
    (hl : LipschitzWith C f) (hb : 0 ≤ b) (hs : Measure.hausdorffMeasure b s < ⊤) :
    Measure.hausdorffMeasure b (f '' s) < ⊤ :=
  (hl.hausdorffMeasure_image_le hb _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hb ENNReal.coe_ne_top) hs)

theorem orbit_measure (hd : dimOK d) (_hs : S ⊆ shifted L a) (hc : IsCompact S)
    (hf : Measure.hausdorffMeasure ((d:ℝ)-1) S < ⊤) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (orbit L S ∩ periodBox L) < ⊤ := by
  classical
  let f : X d × X d → X d := fun p => L.symm (p.1 - p.2)
  have h : Continuous f := L.symm.continuous.comp (continuous_fst.sub continuous_snd)
  obtain ⟨B,hB⟩ := (hc.prod (periodBox_compact L)).exists_bound_of_continuousOn h.continuousOn
  let J := Fin d → ↥(Finset.Icc (-⌈B⌉) ⌈B⌉)
  let T (n : J) := fun y : X d => y - L (fun i => ((n i).val : ℝ))
  have hi : orbit L S ∩ periodBox L ⊆ ⋃ n : J, T n '' S := by
    rintro x ⟨⟨n,hn⟩,hx⟩
    have he : ‖(fun i => (n i : ℝ))‖ ≤ B := by
      simpa only [f,add_sub_cancel_left,L.symm_apply_apply] using
        hB (_,x) ⟨hn,hx⟩
    have hb (i : Fin d) : -⌈B⌉ ≤ n i ∧ n i ≤ ⌈B⌉ := by
      have ha := ((norm_le_pi_norm (fun j => (n j : ℝ)) i).trans he).trans (Int.le_ceil B)
      rw [Real.norm_eq_abs,abs_le] at ha
      exact_mod_cast ha
    let m : J := fun i => ⟨n i,Finset.mem_Icc.mpr (hb i)⟩
    exact mem_iUnion.mpr ⟨m,_,hn,add_sub_cancel_right _ _⟩
  apply lt_of_le_of_lt (measure_mono hi)
  apply P8.finite_iUnion
  intro n
  apply finite_image (C := 1) _ _ hf
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [T]
  · rcases hd with rfl|rfl <;> norm_num

theorem orbit_frontier_subset (hs : S ⊆ shifted L a) (hc : IsCompact S) :
    frontier (orbit L S) ⊆ orbit L (frontier S) := by
  intro x hx
  obtain ⟨n,hn⟩ := (orbit_closed hs hc).frontier_subset hx
  refine ⟨n,subset_closure hn,fun h => hx.2 ?_⟩
  exact interior_maximal (orbit_mono interior_subset) (orbit_open isOpen_interior) ⟨n,h⟩

theorem orbit_finite (hd : dimOK d) (hs : S ⊆ shifted L a) (hc : IsCompact S)
    (hf : Measure.hausdorffMeasure ((d:ℝ)-1) (frontier S) < ⊤) :
    Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (orbit L S) ∩ periodBox L) < ⊤ := by
  exact (measure_mono (inter_subset_inter (orbit_frontier_subset hs hc) Subset.rfl)).trans_lt
    (orbit_measure hd (hc.isClosed.frontier_subset.trans hs) (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset) hf)

end Milton.P9
