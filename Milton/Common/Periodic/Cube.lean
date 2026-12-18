import Milton.Common.Periodic.Cover
import Milton.Common.Periodic.Localize
import Milton.Common.Periodic.Effective
import Milton.Common.LayerEnergy
import Milton.Common.PairUpper

/-! A single sequence of cubical layouts approximates the effective
stiffness and compliance of one physical period lattice. Trial fields
may be selected separately after the layout sequence is fixed. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Filter Set
open scoped Topology Matrix Classical

variable {d : ℕ} {A : Family d} {W : Density d} {h : ℝ} {K : Lattice d}
  {p : Pair d} {R : ℕ → Matrix (Fin d) (Fin d) ℤ}

private theorem small_perturbation {a b h : ℝ} (hab : a < b) :
    ∃ t : ℝ, 0 < t ∧ (1+t)*a + ((1+t)*h)*t < b := by
  have hc : Continuous (fun t : ℝ => (1+t)*a + ((1+t)*h)*t) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1+t)*a + ((1+t)*h)*t) (𝓝[>] 0) (𝓝 a) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hab))).exists

theorem cover_upper (hw : Good W h) (hp : effective K W p)
    (hR : ∀ k : Frequency d, Tendsto (fun n : ℕ =>
      (n:ℝ)⁻¹ • frequency (cube d) (R n *ᵥ k)) atTop (𝓝 (frequency K k)))
    (hm : ∀ᶠ n in atTop, MeasurePreserving (torusCover (R n)) volume volume)
    (P : ℕ → Pair d)
    (he : ∀ᶠ n in atTop, effective (cube d) (fun σ x => W σ (torusCover (R n) x)) (P n))
    (hg : ∀ᶠ n in atTop, Good (fun σ x => W σ (torusCover (R n) x)) h)
    (σ : Sign) (F : V d) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, quad (pick (P n) σ) F ≤ quad (pick p σ) F + δ := by
  obtain ⟨a,⟨z,hz,hi,rfl⟩,_,ha⟩ := (hp.2 σ F).exists_between
    (lt_add_of_pos_right _ hδ)
  obtain ⟨t,ht,ht'⟩ := small_perturbation (h := h) ha
  filter_upwards [hm, he, hg, trial_torusCover hz hR ht] with n hn he' hg' hv
  obtain ⟨v,hv,hclose⟩ := hv
  let u : Wave d := z ∘ torusCover (R n)
  have hu : MemLp u 2 volume := hz.memLp.comp_measurePreserving hn
  have hInt : (∫ x, W σ (torusCover (R n) x) (u x)) = ∫ x, W σ x (z x) := by
    have hm' : AEStronglyMeasurable (fun x => W σ x (z x))
        (volume.map (torusCover (R n))) := by rw [hn.map_eq]; exact hi.1
    exact (integral_map hn.measurable.aemeasurable hm').symm.trans (by rw [hn.map_eq])
  refine ((he'.2 σ F).1 ⟨v,hv,hg'.integrable σ hv.memLp,rfl⟩).trans ?_
  refine (hg'.integral_perturb σ hu hv.memLp ht).trans (le_trans ?_ ht'.le)
  rw [hInt]
  apply add_le_add le_rfl
  have hh := hw.pos
  refine (mul_le_mul_of_nonneg_left (waveErr_le_uniform hu hv.memLp hclose)
    (by positivity)).trans_eq ?_
  field_simp

theorem pairs_cube (hw : ∃ h, ∀ W, A W → Good W h) (ha : Stable A) :
    pairs A = closure {p | ∃ W, A W ∧ effective (cube d) W p} := by
  let s := closure {p | ∃ W, A W ∧ effective (cube d) W p}
  have hs : s ⊆ pairs A := by
    apply closure_mono
    rintro q ⟨W,hW,he⟩
    exact ⟨cube d,W,hW,he⟩
  refine le_antisymm (closure_minimal ?_ isClosed_closure) hs
  rintro p ⟨K,W,hW,hp⟩
  obtain ⟨h,hw⟩ := hw
  have hh := (hw W hW).1
  have hb : ∀ q K W, A W → effective K W q → Bracket h q :=
    fun _ _ W hW he => effective_bracket (hw W hW) he
  have hc : IsCompact s := (compact_pairs h hh hb).of_isClosed_subset isClosed_closure hs
  have hi : ∀ q ∈ s, inverses q.1 q.2 := fun q hq =>
    inverses_of_mem h hh hb q (hs hq)
  obtain ⟨R,hunit,hR⟩ := rounded_matrices K
  have hm := hunit.mono (fun _ hn => mp_torusCover hn)
  let w : ℕ → Density d := fun n σ x => W σ (torusCover (R n) x)
  have ha' : ∀ᶠ n in atTop, A (w n) := hm.mono fun _ hn => ha hW hn
  have hg : ∀ᶠ n in atTop, Good (w n) h := ha'.mono fun n hn => hw _ hn
  have hex (n : ℕ) : ∃ q, Good (w n) h → effective (cube d) (w n) q := by
    by_cases hn : Good (w n) h
    · obtain ⟨q,hq⟩ := hn.effective (cube d)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨p,fun h => (hn h).elim⟩
  choose P hP using hex
  have he := hg.mono (fun n hn => hP n hn)
  exact mem_of_eventual_upper hc hi hp.1 P
    ((ha'.and he).mono (fun n hn => subset_closure ⟨w n,hn⟩))
    (cover_upper (hw W hW) hp hR hm P he hg)

end Milton.Bounds
