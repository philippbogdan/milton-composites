import Milton.P9.BarFixed
import Milton.P9.BarsOn

/-! A dimension-independent assembly on one prescribed lattice. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff InnerProductSpace
variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {A B C δ ε : ℝ} {c : Cell d} {K : Set (X d)} {q : ι → Bar d}
  {J : ι → Set (X d)} {σ : ι → ℕ → Field d}

theorem BarFrame.fixed (h : BarFrame R p B δ c K a q)
    (hC : 0 < C) (hA : 0 < A) (hq : ∀ j, (q j).Control A)
    (hj : ∀ j, FixedJoint (q j).i p (J j) (σ j) C)
    (hδ : δ ≤ ε) (he : δ * (2 * ((B+1)^2 + B^2*A*C)) ≤ ε) :
    ∃ c' : Cell d, c'.lattice = c.lattice ∧ FixedTrial R ε c' K := by
  obtain ⟨c₀,hL,hc,hf⟩ := h.closed_frame
  have hu : IsClosed (augmented c₀ q J) :=
    hc.union (isClosed_iUnion_of_finite (hf.image_closed (fun j => (hj j).shape)))
  let c' : Cell d := ⟨c₀.lattice,augmented c₀ q J,hu.measurableSet.nullMeasurableSet,
    augmented_periodic c₀ q J⟩
  refine ⟨c',hL,hf.openK,hf.inside,hf.solidK.trans (augmented_subset _ _ _),
    (sub_le_sub_left hδ 1).trans hf.large,hu,?_,?_,?_⟩
  · intro hd
    obtain ⟨c'',heq,hs,hi⟩ := hf.augmented_cell hd (fun j => (hj j).shape)
      (fun j => (hj j).finite)
    unfold finiteInterface at hi
    rw [heq,hs] at hi
    exact hi
  · exact fun _ hE => hf.fixed_motion hc hj hE
  · exact fun _ hH => hf.fixed_recover hC hA hq hj he hH

theorem fixed_trial_of_joint {shape : Lattice d → Set (X d) → Prop} (h : BarsOn R shape)
    (hjoint : ∀ (i : Fin d) (p : ℝ → ℝ), ContDiff ℝ ∞ p → tsupport p ⊆ Ioo (-1:ℝ) 1 →
      (∫ s, p s) = 1 → (∫ s, s*p s) = 0 →
      ∃ C, 0 < C ∧ ∃ (J : Set (X d)) (σ : ℕ → Field d), FixedJoint i p J σ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c K, FixedTrial R ε c K ∧ shape c.lattice K := by
  obtain ⟨p,hs,ht,hm,hz,B,hB,hframe⟩ := h
  obtain ⟨A,hA,hq⟩ := Bar.control_exists d B
  obtain ⟨C,hC,hjoint'⟩ := joint_uniform (fun i => hjoint i p hs ht hm hz) (by
    rintro i C D ⟨J,σ,hj⟩ hle
    exact ⟨J,σ,hj.mono hle⟩)
  choose J σ hj using hjoint'
  let b := 2 * ((B+1)^2 + B^2*A*C)
  have hb : 0 < b := by unfold b; positivity
  let δ := min ε (ε/b)
  have hd : 0 < δ := lt_min hε (div_pos hε hb)
  obtain ⟨ι,inst,c,K,a,q,hf,hshape⟩ := hframe δ hd
  obtain ⟨c',hL,hfixed⟩ := hf.fixed hC hA (fun j => hq (q j) (hf.slopes j))
    (fun j => hj (q j).i) (min_le_left _ _) ((le_div_iff₀ hb).mp (min_le_right _ _))
  exact ⟨c',K,hfixed,hL.symm ▸ hshape⟩

end Milton.P9
