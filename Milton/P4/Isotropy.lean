import Milton.P4.Symmetry
import Milton.P6.Cell

/-!
# Exact isotropy

Cubic symmetry is imposed on the binary specimen itself.  Each coordinate
reflection keeps the other two applied fields fixed, so uniqueness in the
cell problem makes the corresponding cross currents vanish.  Coordinate
permutations identify the diagonal currents.  The work identity makes
their common value real at a positive contrast.
-/

noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory
open scoped Milton.P6 Classical InnerProductSpace

def Cubic (S : Set T) : Prop :=
  ∀ r : Motion, ∀ᵐ x : T, r.act x ∈ S ↔ x ∈ S

def basis (i : Ix) : Ix → ℂ := Pi.single i 1

@[simp] theorem basis_apply (i j : Ix) : basis i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

theorem load_basis (i : Ix) : load (basis i) = axis i (mode 0) := by
  apply PiLp.ext
  intro j
  rw [axis_apply, mode_zero]
  change Lp.constL 2 (volume : Measure T) ℂ (basis i j) =
    if j = i then Lp.constL 2 (volume : Measure T) ℂ 1 else 0
  rw [basis_apply]
  split <;> simp

theorem phase_inner (S : Set T) [Fact (MeasurableSet S)] (v : W) :
    ⟪v, (phase S).starProjection v⟫_ℂ =
      (‖(phase S).starProjection v‖ : ℂ)^2 := by
  have h := (Submodule.mem_orthogonal' (phase S) _).mp
    (Submodule.sub_starProjection_mem_orthogonal v) _
    ((phase S).starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  exact h

/-- Flux in the direction of a unit applied field equals dissipated power. -/
theorem work {S : Set T} [Fact (MeasurableSet S)] {z : ℂ} {i : Ix} {E J : W}
    (h : Solves S z (basis i) E J) :
    mean J i = (‖E‖ : ℂ)^2 + (z-1) * (‖(phase S).starProjection E‖ : ℂ)^2 := by
  have ht := (Submodule.mem_orthogonal G _).mp h.2.1 _ h.1
  rw [inner_sub_left, sub_eq_zero] at ht
  rw [mean_inner, ← load_basis, ← ht, fieldLaw_eq h.2.2, fieldLaw,
      inner_add_right, inner_smul_right, phase_inner, inner_self_eq_norm_sq_to_K]
  rfl

private def reflectCoord (j : Ix) : Motion :=
  ⟨Equiv.refl _, fun i => decide (i = j)⟩

private theorem reflect_basis {i j : Ix} (hij : i ≠ j) :
    (reflectCoord j).act (basis i) = basis i := by
  funext k
  by_cases h : k = j
  · subst k
    simp [Motion.act, reflectCoord, Ne.symm hij]
  · simp [Motion.act, reflectCoord, h]

private def permuteCoord (i j : Ix) : Motion :=
  ⟨Equiv.swap i j, fun _ => false⟩

private theorem permute_basis (i j : Ix) : (permuteCoord i j).act (basis i) = basis j := by
  funext k
  have h : Equiv.swap i j k = i ↔ k = j :=
    (Equiv.swap i j).eq_symm_apply.symm.trans (by simp)
  simp [Motion.act, permuteCoord, h]

theorem Cubic.off_diagonal {S : Set T} (hc : Cubic S) (hs : MeasurableSet S)
    {z : ℂ} (hz : slit z) {i j : Ix} (hij : i ≠ j)
    {E J : W} (h : Solves S z (basis i) E J) : mean J j = 0 := by
  have hr := (reflectCoord j).push_solves h (hc (reflectCoord j).inv)
  rw [reflect_basis hij] at hr
  have e := (solves_unique hs hz hr h).2
  have f := congrFun ((reflectCoord j).mean_push J).symm j
  rw [e] at f
  simpa [reflectCoord, Motion.act, neg_eq_self] using f

theorem Cubic.diagonal {S : Set T} (hc : Cubic S) (hs : MeasurableSet S)
    {z : ℂ} (hz : slit z) {i j : Ix} {E J V Y : W}
    (h : Solves S z (basis i) E J) (h' : Solves S z (basis j) V Y) :
    mean J i = mean Y j := by
  have hr := (permuteCoord i j).push_solves h (hc (permuteCoord i j).inv)
  rw [permute_basis] at hr
  have e := (solves_unique hs hz hr h').2
  have f := congrFun ((permuteCoord i j).mean_push J).symm j
  rw [e] at f
  simpa [permuteCoord, Motion.act] using f

theorem mean_add (X Y : W) (i : Ix) : mean (X+Y) i = mean X i + mean Y i := by
  simp only [mean_inner, inner_add_right]

theorem mean_smul (a : ℂ) (X : W) (i : Ix) : mean (a • X) i = a * mean X i := by
  simp only [mean_inner, inner_smul_right]

theorem Cubic.scalar {S : Set T} (hc : Cubic S) (hs : MeasurableSet S) (z : Ratio) :
    ∃ s : ℝ, ∀ e : Ix → ℂ, ∃ E J,
      Solves S (z.val : ℂ) e E J ∧ ∀ i, mean J i = (s : ℂ) * e i := by
  have hz : slit (z.val : ℂ) := Or.inl z.property
  let _ : Fact (MeasurableSet S) := ⟨hs⟩
  choose E J h using fun i => solves_exists S hs (z.val : ℂ) hz (basis i)
  let s : ℝ := ‖E 0‖^2 + (z.val-1) * ‖(phase S).starProjection (E 0)‖^2
  have hs₀ : mean (J 0) 0 = (s : ℂ) := by
    rw [work (h 0)]
    simp [s]
  have hmean (i j : Ix) : mean (J i) j = (s : ℂ) * basis i j := by
    by_cases hji : j = i
    · subst j
      simpa [hs₀] using hc.diagonal hs hz (h i) (h 0)
    · simp [hji, hc.off_diagonal hs hz (Ne.symm hji) (h i)]
  refine ⟨s, ?_⟩
  intro e
  have he : e = ∑ i, e i • basis i := by
    funext j
    simp [Finset.sum_apply, basis_apply]
  have he' := he
  rw [Fin.sum_univ_three] at he'
  have hv := (((h 0).smul (e 0)).add ((h 1).smul (e 1))).add ((h 2).smul (e 2))
  rw [← he'] at hv
  refine ⟨_, _, hv, ?_⟩
  intro i
  simp only [mean_add, mean_smul, hmean]
  conv_rhs => rw [congrFun he' i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Cubic.specimen_exists {S : Set T} (hc : Cubic S) (hs : MeasurableSet S)
    (hp : 0 < volume.real S) (h1 : volume.real S < 1) :
    ∃ s, specimen S s := by
  choose s h using fun z => hc.scalar hs z
  exact ⟨s, hs, hp, h1, h⟩

end Milton.P4
