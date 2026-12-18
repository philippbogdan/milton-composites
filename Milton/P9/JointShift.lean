import Milton.P9.JointAiry

/-!
Move the entire transverse product pressure from one profile to another.
One step changes a single transverse coordinate. A finite sum of such
steps uses the same plateau and leaves axial stress there exactly equal
to the target pressure.
-/
noncomputable section
namespace Milton.P9.Joint
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i k : Fin d} {A B : ℝ}

abbrev Cross (d : ℕ) := Fin d → ℝ → ℝ

def density (s : Finset (Fin d)) (P : Cross d) (x : X d) : ℝ :=
  ∏ j ∈ s, P j (x j)

def load (i : Fin d) (P : Cross d) (x : X d) : V d :=
  density (Finset.univ.erase i) P x • dyad i i

variable {s : Finset (Fin d)} {P Q : Cross d} {θ : ℝ → ℝ}

theorem density_smooth (s : Finset (Fin d)) (hp : ∀ j, Pressure B (P j)) :
    ContDiff ℝ ∞ (density s P) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold density
    simp only [Finset.prod_empty]
    exact contDiff_const
  | @insert j s hj ih =>
    unfold density
    simp only [Finset.prod_insert hj]
    exact ((hp j).smooth.comp (coord j)).mul ih

theorem density_partial (hp : ∀ j, Pressure B (P j)) (hi : i ∉ s) (x : X d) :
    partialX i (density s P) x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact partialX_const 1 _ _
  | @insert j s hj ih =>
    have hne : i ≠ j := fun he => hi (Finset.mem_insert.mpr (Or.inl he))
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have he : density (insert j s) P = fun x => P j (x j) * density s P x := by
      funext y
      simp [density,hj]
    have hs : ContDiff ℝ ∞ (fun y : X d => P j (y j)) := (hp j).smooth.comp (coord j)
    rw [he,partialX_mul hs (density_smooth s hp),ih his,partial_comp (hp j).smooth]
    simp [axis,hne.symm]

theorem density_support (hp : ∀ j, Pressure B (P j)) {x : X d} (hx : x ∈ tsupport (density s P))
    {j : Fin d} (hj : j ∈ s) : x j ∈ Ioo (-1:ℝ) 1 := by
  apply (hp j).support
  have he : tsupport (density s P) ⊆ (fun y : X d => y j) ⁻¹' tsupport (P j) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_apply j))
    exact fun y hy => subset_tsupport _ (fun h => hy (Finset.prod_eq_zero hj h))
  exact he hx

theorem density_bound (s : Finset (Fin d)) (hp : ∀ j, Pressure B (P j)) (x : X d) :
    |density s P x| ≤ B ^ s.card := by
  rw [density,Finset.abs_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => (hp j).bound _)

structure Move (i : Fin d) (θ : ℝ → ℝ) (P Q : Cross d) (σ : Field d) (C : ℝ) : Prop where
  regular : LocalCorrection σ
  bound : ∀ x, ‖σ x‖ ≤ C
  outside : ∀ x, x i ∉ tsupport θ → σ x = 0
  plateau : ∀ x, (θ =ᶠ[𝓝 (x i)] fun _ => 1) → load i P x + σ x = load i Q x

theorem Move.add {σ τ : Field d} {C D : ℝ} {R : Cross d}
    (h : Move i θ P Q σ C) (h' : Move i θ Q R τ D) :
    Move i θ P R (fun x => σ x + τ x) (C+D) where
  regular := correction_add h.regular h'.regular
  bound x := (norm_add_le _ _).trans (add_le_add (h.bound x) (h'.bound x))
  outside x hx := by rw [h.outside x hx,h'.outside x hx,add_zero]
  plateau x hx := by rw [← add_assoc,h.plateau x hx,h'.plateau x hx]

theorem shift_one (hne : k ≠ i) (hb : 0 < B) (ha : 0 < A) (ht : Jet A θ)
    (ht' : tsupport θ ⊆ Ioo (-1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : Cross d, (∀ j, Pressure B (P j)) →
      (∀ j, Pressure B (Q j)) → (∀ j, j ≠ k → Q j = P j) →
      ∃ σ, Move i θ P Q σ C := by
  let s := (Finset.univ.erase i).erase k
  have hi : i ∉ s := fun h => Finset.notMem_erase i _ (Finset.mem_erase.mp h).2
  have hk : k ∉ s := Finset.notMem_erase _ _
  let C := airyBound i k (B ^ s.card) A (804*B)
  have hc : 0 ≤ C := by unfold C airyBound; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro P Q hp hq he
  obtain ⟨H,hh,hh',hd⟩ := primitive hb (hp k) (hq k)
  let β := density s P
  have hβ := density_smooth s hp
  have hbi := density_partial hp hi
  have hbk := density_partial hp hk
  let σ := airy i k β θ H
  have hσ : tsupport σ ⊆ interior (barBox d) := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := airy_support i k β θ H hx
    apply in_cube
    intro j
    by_cases hji : j = i
    · subst j; exact ht' h₁
    by_cases hjk : j = k
    · subst j; exact hh' h₂
    exact density_support hp h₃ (by simp [s,hji,hjk])
  refine ⟨σ,corrected (airy_smooth _ _ hβ ht.smooth hh.smooth) hσ
    (airy_div hne hβ hbi hbk ht.smooth hh.smooth),?_,?_,?_⟩
  · exact fun x => (airy_bound i k (density_bound s hp) ht hh x).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (airy_support i k β θ H h).1)
  · intro x hx
    have hdens (R : Cross d) : density (Finset.univ.erase i) R x = density s R x * R k (x k) :=
      ((Finset.univ.erase i).prod_erase_mul (fun j => R j (x j))
        (by simp [hne] : k ∈ Finset.univ.erase i)).symm
    have hs : density s Q x = density s P x :=
      Finset.prod_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
    unfold σ
    rw [airy_plateau _ _ β H x hx,hd,load,load,hdens P,hdens Q,hs,← add_smul]
    unfold β
    congr 1
    ring

/-- Simultaneous switching of a finite list, with one uniform bound for
all profiles meeting the specified pressure estimates. -/
theorem shift_many (i : Fin d) (hb : 0 < B) (ha : 0 < A) (ht : Jet A θ)
    (ht' : tsupport θ ⊆ Ioo (-1) 1) (s : Finset (Fin d)) (hi : i ∉ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : Cross d, (∀ j, Pressure B (P j)) →
      (∀ j, Pressure B (Q j)) → (∀ j, j ≠ i → j ∉ s → Q j = P j) →
      ∃ σ, Move i θ P Q σ C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,zero_lt_one,fun P Q _ _ he => ⟨fun _ => 0,correction_zero d,
      fun _ => by simp,fun _ _ => rfl,?_⟩⟩
    intro x _
    rw [add_zero]
    have h : density (Finset.univ.erase i) Q x = density (Finset.univ.erase i) P x :=
      Finset.prod_congr rfl fun j hj => by
        rw [he j (Finset.mem_erase.mp hj).1 (Finset.notMem_empty _)]
    rw [load,load,h]
  | @insert k s _ ih =>
    have hik : i ≠ k := fun he => hi (Finset.mem_insert.mpr (Or.inl he))
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    obtain ⟨C,hC,hu⟩ := ih his
    obtain ⟨D,hD,hv⟩ := shift_one hik.symm hb ha ht ht'
    refine ⟨C+D,add_pos hC hD,?_⟩
    intro P Q hp hq he
    let R : Cross d := fun j => if j = k then P j else Q j
    have hr : ∀ j, Pressure B (R j) := by
      intro j
      unfold R
      split
      · exact hp j
      · exact hq j
    obtain ⟨σ,hσ⟩ := hu P R hp hr (by
      intro j hji hjs
      by_cases hj : j = k
      · simp [R,hj]
      · simp [R,hj,he j hji (by simp [hj,hjs])])
    obtain ⟨τ,hτ⟩ := hv R Q hr hq (fun j hj => by simp [R,hj])
    exact ⟨_,hσ.add hτ⟩

theorem shift (i : Fin d) (hb : 0 < B) (ha : 0 < A) (ht : Jet A θ)
    (ht' : tsupport θ ⊆ Ioo (-1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : Cross d, (∀ j, Pressure B (P j)) →
      (∀ j, Pressure B (Q j)) → ∃ σ, Move i θ P Q σ C := by
  obtain ⟨C,hC,hu⟩ := shift_many i hb ha ht ht' (Finset.univ.erase i) (Finset.notMem_erase _ _)
  exact ⟨C,hC,fun P Q hp hq => hu P Q hp hq fun j hj h' => (h' (by simp [hj])).elim⟩

end Milton.P9.Joint
