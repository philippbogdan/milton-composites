import Milton.P8.ContactRelease
import Milton.Companion.P8.RigidContacts

/-!
From an open neighborhood and full displacement estimate to the dual
strain data used by the gluing and exact recovery proofs.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ} {c : Cell d} {U : Set (X d)}

theorem integral_sym_le {G : X d → Array₂ d} (hg : MemLp G 2 c.avg) :
    (∫ x, ‖sym (G x)‖^2 ∂c.avg) ≤ ∫ x, ∑ i, ∑ j, (G x i j)^2 ∂c.avg := by
  have hint (x : Array₂ d) : ‖sym x‖ ^ 2 ≤ ∑ i, ∑ j, (x i j)^2 := by
    change ‖(sym x).val‖^2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ ∑ i, ∑ j, ((x i j)^2 + (x j i)^2) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        change ((x i j + x j i) / 2)^2 ≤ _
        nlinarith [sq_nonneg (x i j - x j i)]
      _ = _ := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => (x j i)^2)]
        ring
  apply integral_mono (memLp_sym hg).norm.integrable_sq
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (memLp_entry hg i j).integrable_sq)
  exact fun x => hint (G x)

theorem per_closure {L : Lattice d} (h : periodic L (fun x => x ∈ U)) :
    periodic L (fun x => x ∈ closure U) := by
  intro n x
  let e := Homeomorph.addRight (L (fun i => ↑(n i)))
  have he : e ⁻¹' U = U := Set.ext fun y => iff_of_eq (h n y)
  change (x ∈ e ⁻¹' closure U) = (x ∈ closure U)
  rw [e.preimage_closure,he]

theorem per_interior {L : Lattice d} (h : periodic L (fun x => x ∈ U)) :
    periodic L (fun x => x ∈ interior U) := by
  intro n x
  let e := Homeomorph.addRight (L (fun i => ↑(n i)))
  have he : e ⁻¹' U = U := Set.ext fun y => iff_of_eq (h n y)
  change (x ∈ e ⁻¹' interior U) = (x ∈ interior U)
  rw [e.preimage_interior,he]

theorem regular_closure_ae {μ : Measure (X d)} (hu : μ (frontier U) = 0) :
    closure U =ᵐ[μ] U := by
  have hf : ∀ᵐ x ∂μ, x ∉ frontier U := ae_iff.mpr (by simpa using hu)
  filter_upwards [hf] with x hx
  exact ⟨fun h => interior_subset (by_contra fun hn => hx ⟨h,hn⟩),
    fun h => subset_closure h⟩

theorem rigidContact_of_lemma86 (h : Lemma86) : RigidContact := by
  classical
  intro d hd R hb ht ε hε
  let δ := min ε 1
  have hp : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨c,U,_,hc,hf,ho,hu,hsub,hsmall,hreg,hforce,hrec⟩ := h d hd R hb ht δ hp
  rw [frontier_compl] at hf
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨c,closure U,hc,hf,hsub.trans (ho.subset_interior_iff.mpr subset_closure),
    isClosed_closure,per_closure hu,measure_mono_null frontier_closure_subset hreg,?_,?_,?_⟩
  · rw [measureReal_def,measure_congr (regular_closure_ae hreg)]
    exact hsmall.trans_le hδε
  · intro H y hy
    obtain ⟨⟨-,w,G,hw,he⟩,hz⟩ := hy
    apply hforce H w G hw
    filter_upwards [he,hz] with x he hz using fun hx => he.symm.trans (hz hx)
  · intro H hH
    obtain ⟨w,G,hw,he,_,hz,hg⟩ := hrec H hH
    let y : Field d := fun x => if x ∈ U then H + sym (G x) else H
    have hae : y =ᵐ[c.avg] fun x => H + sym (G x) := by
      filter_upwards [hz] with x hx
      by_cases ha : x ∈ U
      · simp [y,ha]
      · simp [y,ha,hx ha,sym_zero]
    have ha := (strain_of_gradient hw).1
    have hat := atMean_add (atMean_const c H) ha
    rw [add_zero] at hat
    refine ⟨y,⟨⟨⟨?_,(memLp_congr_ae hae).mpr hat.2.1,(integral_congr_ae hae).trans hat.2.2⟩,
      w,G,hw,hae⟩,?_⟩,?_,?_⟩
    · intro n x
      simp only [y,hu n x,hw.2.1 n x]
    · filter_upwards [hae,he] with x hy he using fun hx => hy.trans (he hx)
    · intro x hx
      exact ite_eq_right (fun ha => hx (subset_closure ha))
    · calc
        _ = ∫ x, ‖sym (G x)‖ ^ 2 ∂c.avg := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          rw [hx,add_sub_cancel_left]
        _ ≤ _ := (integral_sym_le hw.2.2.2.1).trans (hg.trans (mul_le_mul_of_nonneg_right
          (show δ ^ 2 ≤ ε by have hs : δ ≤ 1 := min_le_right _ _; nlinarith) (sq_nonneg _)))

end Milton.P8
