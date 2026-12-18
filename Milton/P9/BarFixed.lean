import Milton.P9.BarDisplacement

/-!
# A single closed solid with prescribed zero strain infima

The bars receive fixed joints before either displacement or stress is
selected. The approximating strains vanish on the core. A stress
approximation is Cauchy on the entire period and eventually zero at
each point outside the completed solid. The three estimates hold on
one and the same cell.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {A B C δ ε : ℝ} {c : Cell d} {K : Set (X d)} {q : ι → Bar d}
  {J : ι → Set (X d)} {σ : ι → ℕ → Field d}

structure FixedTrial (R : Submodule ℝ (V d)) (ε : ℝ) (c : Cell d)
    (K : Set (X d)) : Prop where
  openK : IsOpen K
  inside : K ⊆ openPeriod c.lattice
  solid : K ⊆ c.solid
  large : 1 - ε ≤ c.avg.real K
  closed : IsClosed c.solid
  finite : dimOK d → finiteInterface c
  release : ∀ E ∈ Rᗮ, ∀ b : ℝ, 0 < b → ∃ w : X d → X d,
    ContDiff ℝ ∞ w ∧ periodic c.lattice w ∧ (∀ x ∈ K, trialStrain E w x = 0) ∧
    (∫ x in c.solid, ‖trialStrain E w x‖^2 ∂c.avg) ≤ b
  recover : ∀ H ∈ R, ∃ y : ℕ → Field d,
    (∀ n, ContDiff ℝ ∞ (y n) ∧ periodic c.lattice (y n) ∧
      (∫ x, y n x ∂c.avg) = H ∧ ∀ x i, divStress (y n) x i = 0) ∧
    (∀ b : ℝ, 0 < b → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖y n x - y m x‖^2 ∂c.avg) ≤ b) ∧
    (∀ x, x ∉ c.solid → ∀ᶠ n in atTop, y n x = 0) ∧
    (∀ n, ∀ x ∈ K, y n x = H) ∧
    ∀ n, (∫ x, ‖y n x - H‖^2 ∂c.avg) ≤ ε * ‖H‖^2

namespace BarFrame
variable (h : BarFrame R p B δ c K a q)
include h

theorem closed_frame :
    ∃ c' : Cell d, c'.lattice = c.lattice ∧ IsClosed c'.solid ∧
      BarFrame R p B δ c' K a q := by
  have hp : periodic c.lattice (fun x => x ∈ closure c.solid) := by
    intro n x
    let e := Homeomorph.addRight (c.lattice (fun i => ↑(n i)))
    have he : e ⁻¹' c.solid = c.solid := Set.ext fun y => iff_of_eq (c.repeats n y)
    change (x ∈ e ⁻¹' closure c.solid) = (x ∈ closure c.solid)
    rw [e.preimage_closure,he]
  let c' : Cell d := ⟨c.lattice,closure c.solid,
    isClosed_closure.measurableSet.nullMeasurableSet,hp⟩
  refine ⟨c',rfl,isClosed_closure,h.openK,h.inside,h.solidK.trans subset_closure,
    h.large,?_,h.stay,h.separate,?_,h.slopes,h.small,?_,?_⟩
  · intro hd
    have hf := h.finite hd
    refine ⟨isClosed_closure,?_⟩
    change Measure.hausdorffMeasure _ (frontier (closure c.solid) ∩ periodBox c.lattice) < _
    rw [hf.1.closure_eq]
    exact hf.2
  · intro j z hz
    have he : interior (q j).region ⊆ c.solidᶜ := by
      change interior ((q j).homeo '' barBox d) ⊆ _
      rw [← (q j).homeo.image_interior]
      rintro _ ⟨y,hy,rfl⟩
      exact h.clear j y hy
    have ht := interior_maximal he isOpen_interior ((q j).point_interior hz)
    rwa [interior_compl] at ht
  · intro E hE
    obtain ⟨w,hw,hpw,hz,hend⟩ := h.motion E hE
    refine ⟨w,hw,hpw,?_,hend⟩
    have he : c.solid ⊆ {x | trialStrain E w x = 0} := fun x hx => hz x hx
    exact fun _ hx => closure_minimal he
      (isClosed_eq (trialStrain_continuous hw) continuous_const) hx
  · intro H hH
    obtain ⟨y,hy,hpy,hm,hd,hk,hb,hu,ht⟩ := h.recover H hH
    exact ⟨y,hy,hpy,hm,hd,hk,hb,fun x hx => (hu x hx).imp_left (fun h => subset_closure h),ht⟩

theorem fixed_motion (hc : IsClosed c.solid) (hj : ∀ j, FixedJoint (q j).i p (J j) (σ j) C)
    {E : V d} (hE : E ∈ Rᗮ) (ε : ℝ) (hε : 0 < ε) :
    ∃ W : X d → X d, ContDiff ℝ ∞ W ∧ periodic c.lattice W ∧
      (∀ x ∈ K, trialStrain E W x = 0) ∧
      (∫ x in augmented c q J, ‖trialStrain E W x‖^2 ∂c.avg) ≤ ε := by
  let V₀ := volume.real (openPeriod c.lattice)
  have hv : 0 < V₀ := measureReal_openPeriod_pos _
  let b := ε * V₀ / ((Fintype.card ι : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨w,hw,hp,hz,hend⟩ := h.motion E hE
  choose u hu he using fun j => Bar.fixed_slide hw (hend j) (hj j) hb
  refine ⟨patched c.lattice a w u,h.patched_smooth hw hu,patched_periodic hp _ _,?_,?_⟩
  · intro x hx
    exact (trialStrain_eventuallyEq (h.patched_solid w hu (h.solidK hx)) E).trans
      (hz x (h.solidK hx))
  · refine (h.motion_cost hc (fun j => (hj j).shape) hw hp hz hu he).trans ?_
    rw [mul_left_comm]
    apply (inv_mul_le_iff₀ hv).mpr
    calc
      _ ≤ ((Fintype.card ι:ℝ)+1) * b :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
      _ = _ := by unfold b; rw [mul_div_cancel₀ _ (by positivity),mul_comm]

theorem fixed_recover (hC : 0 < C) (hA : 0 < A) (hq : ∀ j, (q j).Control A)
    (hj : ∀ j, FixedJoint (q j).i p (J j) (σ j) C)
    (he : δ * (2 * ((B+1)^2 + B^2*A*C)) ≤ ε) {H : V d} (hH : H ∈ R) :
    ∃ z : ℕ → Field d,
      (∀ n, ContDiff ℝ ∞ (z n) ∧ periodic c.lattice (z n) ∧
        (∫ x, z n x ∂c.avg) = H ∧ ∀ x i, divStress (z n) x i = 0) ∧
      (∀ b : ℝ, 0 < b → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
        (∫ x, ‖z n x - z m x‖^2 ∂c.avg) ≤ b) ∧
      (∀ x, x ∉ augmented c q J → ∀ᶠ n in atTop, z n x = 0) ∧
      (∀ n, ∀ x ∈ K, z n x = H) ∧
      ∀ n, (∫ x, ‖z n x - H‖^2 ∂c.avg) ≤ ε * ‖H‖^2 := by
  obtain ⟨y,hy,hp,hm,hd,hk,hb,hu,ht⟩ := h.recover H hH
  unfold Bar.axial at ht
  choose t ht hy' using ht
  let g := fun n j => (q j).repair (t j) (σ j n)
  have hg (n j) : BarStress (q j) (g n j) := (q j).repair_stress (t j) ((hj j).correct n)
  have ho (n j) : OnBar (q j) (g n j) := (hg n j).toOnBar
  refine ⟨fun n => patched c.lattice a y (g n),?_,?_,?_,?_,?_⟩
  · exact fun n => h.patched_stress hy hp hm hd (hg n)
  · exact h.insertions_cauchy ho
      (fun j => (hq j).cauchy hA (t j) (hj j).correct (hj j).cauchy) y
  · exact h.patched_vanish (σ := fun n j => σ j n) hp hu hy'
      (fun n j => (hj j).correct n) (fun j => (hj j).vanishes)
  · intro n x hx
    exact (h.patched_solid y (ho n) (h.solidK hx)).eq_of_nhds.trans (hk x hx)
  · intro n
    refine (h.recovery_cost (A := B^2*A*C) hy.continuous hk hb (ho n)
      (by positivity) ?_).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    intro j
    have ht' : (t j)^2 ≤ (B * ‖H‖)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht j) 2
    have hr := (q j).pos
    have hs := (hj j).correct n
    refine ((hq j).repair_cost (t j) hs.smooth.continuous hs.compact).trans ?_
    calc
      _ ≤ (B * ‖H‖)^2 * (A * (q j).r^d) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht' (by positivity)) ((hj j).bound n)
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = _ := by ring

end BarFrame
end Milton.P9
