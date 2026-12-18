import Milton.P4.Isotropy
import Milton.P6.Widths

/-!
# A measurable chamber for the signed permutations

Two different rows can agree on a point only on the kernel of a nonzero
integer character. This kernel has Haar measure zero. We can therefore
choose the least representative in each finite orbit and assemble copies
of any part of that chamber with an exact volume identity.
-/

noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory Filter Set
open scoped Milton.P6 Classical

namespace Motion

private def row (r : Motion) (i : Ix) : Ix → ℤ :=
  Pi.single (r.p i) (if r.flip i then -1 else 1)

private theorem row_injective : Function.Injective row := by
  intro r s hrs
  have he (i : Ix) := congrFun (congrFun hrs i) (r.p i)
  have hp : r.p = s.p := by
    apply Equiv.ext
    intro i
    by_contra hn
    have h := he i
    simp only [row, Pi.single_eq_same, Pi.single_eq_of_ne hn] at h
    split at h <;> norm_num at h
  have hf : r.flip = s.flip := by
    funext i
    have h := he i
    simp only [row, hp, Pi.single_eq_same] at h
    cases hr : r.flip i <;> cases hs : s.flip i <;> first | rfl | norm_num [hr, hs] at h
  cases r
  cases s
  congr

private theorem sum_row (r : Motion) (i : Ix) (x : T) :
    ∑ j, r.row i j • x j = r.act x i := by
  rw [Finset.sum_eq_single (r.p i)]
  · unfold act
    simp only [row, Pi.single_eq_same]
    split <;> simp
  · intro j _ hj
    simp [row, Pi.single_eq_of_ne hj]
  · simp

private theorem ae_ne_act {r s : Motion} (hn : r ≠ s) :
    ∀ᵐ x : T, r.act x ≠ s.act x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (row_injective.ne hn)
  let d := r.row i - s.row i
  have hd : d ≠ 0 := sub_ne_zero.mpr hi
  have h0 : volume (stripe d 0 0) = 0 :=
    (measureReal_eq_zero_iff (by finiteness)).mp (volume_stripe hd 0 (by simp))
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro x hx
  have he : r.act x = s.act x := not_not.mp hx
  have hf : fast d 0 x = 0 := by
    simp only [fast_apply, d, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sum_row, he,
      sub_self, smul_zero]
  change fast d 0 x ∈ band 0
  simp [hf, band]

theorem ae_injective : ∀ᵐ x : T, Function.Injective (fun r : Motion => r.act x) := by
  suffices h : ∀ᵐ x : T, ∀ r s : Motion, r.act x = s.act x → r = s from
    h.mono fun _ hx _ _ => hx _ _
  refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ?_
  by_cases h : r = s
  · exact Eventually.of_forall fun _ _ => h
  · exact (ae_ne_act h).mono fun _ hx he => (hx he).elim

end Motion

private def number (i : Ix) (x : T) : ℝ :=
  (AddCircle.measurableEquivIco 1 0 (x i)).val

private theorem measurable_number (i : Ix) : Measurable (number i) :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
    (measurable_pi_apply i))

/-- Lexicographic order of the representatives in the half-open cube. -/
private def key (x : T) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  toLex (number 0 x, toLex (number 1 x, number 2 x))

private theorem key_injective : Function.Injective key := by
  intro x y h
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  funext i
  apply (AddCircle.measurableEquivIco 1 0).injective
  apply Subtype.ext
  change number i x = number i y
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem measurable_key_le (r : Motion) :
    MeasurableSet {x : T | key x ≤ key (r.act x)} := by
  have hr (i : Ix) := (measurable_number i).comp r.continuous_act.measurable
  simp only [key, Prod.Lex.toLex_le_toLex, ofPred_or, ofPred_and]
  exact (measurableSet_lt (measurable_number 0) (hr 0)).union
    ((measurableSet_eq_fun (measurable_number 0) (hr 0)).inter
      ((measurableSet_lt (measurable_number 1) (hr 1)).union
        ((measurableSet_eq_fun (measurable_number 1) (hr 1)).inter
          (measurableSet_le (measurable_number 2) (hr 2)))))

theorem exists_chamber :
    ∃ U : Set T, MeasurableSet U ∧ ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U := by
  let U := {x : T | ∀ r : Motion, key x ≤ key (r.act x)}
  refine ⟨U, ?_, ?_⟩
  · unfold U
    rw [ofPred_forall]
    exact MeasurableSet.iInter measurable_key_le
  filter_upwards [Motion.ae_injective] with x hx
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ
    (fun r : Motion => key (r.inv.act x))
    ⟨⟨Equiv.refl Ix, fun _ => false⟩, Finset.mem_univ _⟩
  refine ⟨r, ?_, ?_⟩
  · intro s
    simpa only [Motion.inv_inv, Motion.mul_act] using
      hr (s.mul r.inv).inv (Finset.mem_univ _)
  · intro s hs
    have hsr : key (s.inv.act x) ≤ key (r.inv.act x) := by
      simpa only [Motion.mul_act, Motion.act_inv] using hs (r.inv.mul s)
    have he := key_injective (le_antisymm hsr (hr s (Finset.mem_univ _)))
    have h : s.inv = r.inv := hx he
    simpa only [Motion.inv_inv] using congrArg Motion.inv h

def saturation (S : Set T) : Set T := ⋃ r : Motion, r.inv.act ⁻¹' S

theorem saturation_cubic (S : Set T) : Cubic (saturation S) := by
  intro r
  refine Eventually.of_forall fun x => ?_
  simp only [saturation, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨(q.inv.mul r).inv, by simpa only [Motion.inv_inv, Motion.mul_act] using hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨(q.inv.mul r.inv).inv, by
      simpa only [Motion.inv_inv, Motion.mul_act, Motion.inv_act] using hq⟩

theorem measurable_saturation {S : Set T} (hS : MeasurableSet S) :
    MeasurableSet (saturation S) :=
  MeasurableSet.iUnion fun r => hS.preimage r.inv.continuous_act.measurable

theorem chamber_ae_disjoint {U : Set T}
    (hU : ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U) :
    Pairwise (fun r s : Motion => AEDisjoint volume
      ((r.inv.act : T → T) ⁻¹' U) ((s.inv.act : T → T) ⁻¹' U)) := by
  intro r s hn
  refine measure_mono_null ?_ (ae_iff.mp hU)
  intro x hx hu
  exact hn (hu.unique hx.1 hx.2)

theorem volume_saturation {U S : Set T}
    (hU : ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U)
    (hS : MeasurableSet S) (hsub : S ⊆ U) :
    volume.real (saturation S) = (Fintype.card Motion : ℝ) * volume.real S := by
  have hd : Pairwise (fun r s : Motion => AEDisjoint volume
      ((r.inv.act : T → T) ⁻¹' S) ((s.inv.act : T → T) ⁻¹' S)) :=
    fun _ _ hn => (chamber_ae_disjoint hU hn).mono (preimage_mono hsub) (preimage_mono hsub)
  have hm (r : Motion) : NullMeasurableSet ((r.inv.act : T → T) ⁻¹' S) volume :=
    (hS.preimage r.inv.continuous_act.measurable).nullMeasurableSet
  unfold saturation
  rw [measureReal_def, measure_iUnion₀ hd hm, tsum_fintype]
  have hp (r : Motion) := r.inv.preserve.measure_preimage hS.nullMeasurableSet
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, measureReal_def]

theorem Motion.card : Fintype.card Motion = 48 := by
  let e : Motion ≃ Equiv.Perm Ix × (Ix → Bool) :=
    ⟨fun r => (r.p, r.flip), fun v => ⟨v.1, v.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]
  simp [Ix, Nat.factorial]

theorem volume_chamber {U : Set T}
    (hU : ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U) (hm : MeasurableSet U) :
    volume.real U = 1/48 := by
  have he : saturation U =ᵐ[volume] univ := by
    filter_upwards [hU] with x hx
    obtain ⟨r, hr, _⟩ := hx
    simp only [saturation, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact ⟨r, hr⟩
  have hv := volume_saturation hU hm (Subset.refl U)
  rw [measureReal_congr he, probReal_univ, Motion.card] at hv
  norm_num at hv
  linarith

end Milton.P4
