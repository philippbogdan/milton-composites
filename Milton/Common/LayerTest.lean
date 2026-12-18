import Milton.Common.Isotropize
import Milton.Common.Periodic.Symbol

/-!
Exact responses follow from the two variational layer inequalities when
both jumps meet their wave constraints. This also certifies the homogeneous
layout using only the constant trials and the effective inverse relation.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {p u m : Pair d} {k : Frequency d} {t : ℝ}

theorem pick_inverses (hp : inverses p.1 p.2) (σ : Sign) :
    inverses (pick p σ) (pick p σ.flip) := by
  cases σ
  · exact hp
  · exact hp.symm

theorem layerOK.response (hl : layerOK p u m k t)
    (hp : inverses p.1 p.2) (hu : inverses u.1 u.2) (hm : inverses m.1 m.2)
    (σ : Sign) (F G : V d) (he : symbol σ (frequency (cube d) k) (F-G))
    (hj : symbol σ.flip (frequency (cube d) k) (pick p σ F - pick u σ G)) :
    pick m σ (t • F + (1-t) • G) = t • pick p σ F + (1-t) • pick u σ G := by
  let X := pick p σ F
  let Y := pick u σ G
  have hf := hl σ F G he
  have hg := hl σ.flip X Y hj
  have hv := symbol_inner he hj
  have ha := ((pick_inverses hp σ).fenchel_eq F X).mpr rfl
  have hb := ((pick_inverses hu σ).fenchel_eq G Y).mpr rfl
  apply ((pick_inverses hm σ).fenchel_eq _ _).mp
  apply le_antisymm _ ((pick_inverses hm σ).fenchel _ _)
  have hw : ⟪t • F + (1-t) • G, t • X + (1-t) • Y⟫_ℝ =
      t * ⟪F,X⟫_ℝ + (1-t) * ⟪G,Y⟫_ℝ := by
    change ⟪F-G,X-Y⟫_ℝ = 0 at hv
    simp only [inner_sub_left, inner_sub_right] at hv
    simp only [inner_add_left, inner_add_right, v_inner_smul_left, v_inner_smul_right]
    linarith [congrArg (fun x : ℝ => t * (1-t) * x) hv]
  refine (add_le_add hf hg).trans ?_
  change t * quad (pick p σ) F + (1-t) * quad (pick u σ) G +
    (t * quad (pick p σ.flip) X + (1-t) * quad (pick u σ.flip) Y) ≤
      2 * ⟪t • F + (1-t) • G, t • X + (1-t) • Y⟫_ℝ
  rw [hw]
  linarith [congrArg (fun x : ℝ => t*x) ha, congrArg (fun x : ℝ => (1-t)*x) hb]

theorem layerOK.saturated (hl : layerOK p u m k t)
    (hp : inverses p.1 p.2) (hu : inverses u.1 u.2) (hm : inverses m.1 m.2)
    (σ : Sign) (F : V d)
    (hj : symbol σ.flip (frequency (cube d) k) (pick p σ F - pick u σ F)) :
    pick m σ F = t • pick p σ F + (1-t) • pick u σ F := by
  have he : symbol σ (frequency (cube d) k) (F-F) := by
    rw [sub_self, ← mem_symbolSpace]
    exact Submodule.zero_mem _
  have h := hl.response hp hu hm σ F F he hj
  rwa [← add_smul, show t + (1-t) = 1 from by ring, one_smul] at h

theorem effective.uniform_bound {K : Lattice d} {W : Density d} (he : effective K W p)
    (σ : Sign) (F : V d) (v : ℝ) (hv : ∀ x, W σ x F = v) :
    quad (pick p σ) F ≤ v := by
  have heq : (fun x => W σ x F) = (fun _ => v) := funext hv
  apply (he.2 σ F).1
  refine ⟨_,trial_const K σ F,?_,?_⟩
  · exact heq.symm ▸ (integrable_const v)
  · rw [heq]
    simp

theorem pairs_constant {A : Family d} (hall : realizesAll A)
    (hp : inverses p.1 p.2) (hA : A (fun σ _ F => quad (pick p σ) F)) :
    p ∈ pairs A := by
  obtain ⟨m,he⟩ := hall _ hA (cube d)
  have hle (σ) (F) : quad (pick m σ) F ≤ quad (pick p σ) F :=
    he.uniform_bound σ F _ fun _ => rfl
  have hc : m.1 = p.1 := by
    apply ContinuousLinearMap.ext
    intro F
    apply (he.1.fenchel_eq F (p.1 F)).mp
    exact le_antisymm
      ((add_le_add (hle .plus F) (hle .minus (p.1 F))).trans_eq
        ((hp.fenchel_eq F (p.1 F)).mpr rfl)) (he.1.fenchel _ _)
  have hs : m.2 = p.2 := by
    apply ContinuousLinearMap.ext
    intro F
    apply pd_injective hp.1
    rw [(hp.2.2 F).2, ← hc, (he.1.2.2 F).2]
  rw [← Prod.ext hc hs]
  exact subset_closure ⟨_,_,hA,he⟩

end Milton.Bounds
