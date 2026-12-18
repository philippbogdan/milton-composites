import Milton.P8.Slab
import Milton.P8.GradientWave
import Milton.Common.Periodic.Parseval

/-!
The scalar slab profile has no frequency transverse to its axis.
A translation through half a period of a transverse wave leaves the
profile unchanged and reverses that wave. Parseval then gives the
required orthogonality even against nonsmooth admissible fields.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {L : Lattice d} {p : Phase} {n : X d}
variable {i : Fin d} {k : Fin d → ℤ} {t : ℝ} {u v : X d → ℝ} {a : ℝ}

def scalarMode (c : Cell d) (u v : X d → ℝ) := ∫ x, u x * v x ∂c.avg

theorem scalarMode_add {w : X d → ℝ} (hu : MemLp u 2 c.avg)
    (hv : MemLp v 2 c.avg) (hw : MemLp w 2 c.avg) :
    scalarMode c (u+v) w = scalarMode c u w + scalarMode c v w := by
  simp only [scalarMode, Pi.add_apply, add_mul]
  exact integral_add (hu.integrable_mul hw) (hv.integrable_mul hw)

theorem scalar_orthogonal_of_modes (hu : MemLp u 2 c.avg) (hv : MemLp v 2 c.avg)
    (h : ∀ k, (scalarMode c u (cw c.lattice k) = 0 ∧ scalarMode c u (sw c.lattice k) = 0) ∨
      (scalarMode c v (cw c.lattice k) = 0 ∧ scalarMode c v (sw c.lattice k) = 0)) :
    (∫ x, u x * v x ∂c.avg) = 0 := by
  have hp (w : X d → ℝ) (hw : MemLp w 2 c.avg) :
      HasSum (fun k => scalarMode c w (cw c.lattice k)^2 + scalarMode c w (sw c.lattice k)^2)
      (∫ x, w x ^ 2 ∂c.avg) := periodicParseval c.lattice hw
  have he : (∫ x, ((u+v) x)^2 ∂c.avg) =
      (∫ x, u x ^ 2 ∂c.avg) + (∫ x, v x ^ 2 ∂c.avg) := by
    refine (hp _ (hu.add hv)).unique (((hp u hu).add (hp v hv)).congr_fun fun k => ?_)
    rw [scalarMode_add hu hv (memLp_continuous c (cw_smooth _ _).continuous),
      scalarMode_add hu hv (memLp_continuous c (sw_smooth _ _).continuous)]
    rcases h k with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;> ring
  have hs : (∫ x, ((u+v) x)^2 ∂c.avg) =
      (∫ x, u x^2 ∂c.avg) + (∫ x, v x^2 ∂c.avg) + 2 * ∫ x, u x * v x ∂c.avg := by
    rw [← integral_const_mul, ← integral_add hu.integrable_sq hv.integrable_sq]
    have hi : Integrable (fun x => u x^2 + v x^2) c.avg :=
      hu.integrable_sq.add hv.integrable_sq
    have hi' : Integrable (fun x => 2 * (u x * v x)) c.avg :=
      (hu.integrable_mul hv).const_mul 2
    rw [← integral_add hi hi']
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.add_apply]
    ring
  linarith

theorem periodic_integral_flip (hp : periodic L u) (b : X d)
    (h : ∀ x, u (x+b) = -(u x)) : (∫ x, u x ∂periodMeasure L) = 0 := by
  have he := integral_add_periodic_univ hp b
  simp only [h, integral_neg] at he
  linarith

theorem transverse_wave (L : Lattice d) {j : Fin d} (hj : j ≠ i) (hk : k j ≠ 0) :
    ∃ b, (∀ x, slabProfile L i t (x+b) = slabProfile L i t x) ∧
      ∀ x, wave L k (x+b) = wave L k x + Real.pi := by
  let a := 1 / (2 * (k j : ℝ))
  let b := L (Pi.single j a)
  have hb : L.symm b = Pi.single j a := L.symm_apply_apply _
  refine ⟨b,fun x => ?_,fun x => ?_⟩
  · simp [slabProfile, map_add, hb, Ne.symm hj]
  · change phaseMap L k (x+b) = phaseMap L k x + _
    rw [map_add]
    congr 1
    change 2 * Real.pi * (∑ l, (k l : ℝ) * L.symm b l) = Real.pi
    rw [hb, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ hl => by
      simp [hl]), Pi.single_eq_same]
    have hk' : (k j : ℝ) ≠ 0 := by exact_mod_cast hk
    unfold a
    field_simp

theorem transverse_zero (c : Cell d) {j : Fin d} (hj : j ≠ i) (hk : k j ≠ 0) (t : ℝ) :
    scalarMode c (slabProfile c.lattice i t) (cw c.lattice k) = 0 ∧
      scalarMode c (slabProfile c.lattice i t) (sw c.lattice k) = 0 := by
  obtain ⟨b,hb,he⟩ := transverse_wave (t := t) c.lattice hj hk
  constructor
  · apply periodic_integral_flip (L := c.lattice) (u := fun x =>
      slabProfile c.lattice i t x * cw c.lattice k x) _ b
    · intro x
      rw [hb,cw,he,Real.cos_add_pi,mul_neg]
      rfl
    · intro m x
      dsimp only
      rw [slabProfile_periodic _ _ _ m x,cw_periodic _ _ m x]
  · apply periodic_integral_flip (L := c.lattice) (u := fun x =>
      slabProfile c.lattice i t x * sw c.lattice k x) _ b
    · intro x
      rw [hb,sw,he,Real.sin_add_pi,mul_neg]
      rfl
    · intro m x
      dsimp only
      rw [slabProfile_periodic _ _ _ m x,sw_periodic _ _ m x]

theorem axial_jump (p : Phase) (hL : ∀ x, L.symm x i = ∑ j, n j * x j)
    (hk : k ≠ 0) (hs : ∀ j, j ≠ i → k j = 0) :
    jump p (waveVector L k) = jump p n := by
  have hi : k i ≠ 0 := by
    intro he
    exact hk (funext fun j => by
      by_cases hj : j = i
      · subst j; exact he
      · exact hs j hj)
  have he : waveVector L k = (k i : ℝ) • n := by
    ext j
    change (∑ l, (k l : ℝ) * L.symm (Pi.single j 1) l) = (k i : ℝ) * n j
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun l _ hl => by simp [hs l hl]), hL]
    simp [Pi.single_apply]
  rw [he, jump_smul p n (by exact_mod_cast hi : (k i : ℝ) ≠ 0)]

theorem WavePair.scalar_zero {z : Field d} {F H : V d}
    (h : WavePair c.lattice k u v a) (hk : k ≠ 0) (hz : primal c p.other H z)
    (hF : F ∈ jump p (waveVector c.lattice k)) :
    scalarMode c (fun x => ⟪F,z x⟫_ℝ) u = 0 := by
  have hw := work (h.primal_mode hk hF) hz
  rw [inner_zero_left] at hw
  unfold scalarMode
  refine Eq.trans (integral_congr_ae ?_) hw
  filter_upwards with x
  rw [v_inner_smul_left, mul_comm]

theorem slabProfile_orthogonal {z : Field d} {F H : V d}
    (hL : ∀ x, c.lattice.symm x i = ∑ j, n j * x j)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : primal c p.other H z) (hF : F ∈ jump p n) :
    (∫ x, slabProfile c.lattice i t x * ⟪F,z x⟫_ℝ ∂c.avg) = 0 := by
  have hm : MemLp (fun x => ⟪F,z x⟫_ℝ) 2 c.avg :=
    memLp_clm (primal_atMean hz).2.1 (innerSL ℝ F)
  apply scalar_orthogonal_of_modes (slabProfile_lp c i ht1) hm
  intro k
  by_cases hk : k = 0
  · left
    simp [hk,scalarMode,cw,sw,wave,slabProfile_mean c i ht ht1]
  by_cases hs : ∀ j, j ≠ i → k j = 0
  · have hf : F ∈ jump p (waveVector c.lattice k) := by rwa [axial_jump p hL hk hs]
    exact Or.inr ⟨(cw_pair _ k).scalar_zero hk hz hf,(sw_pair _ k).scalar_zero hk hz hf⟩
  · push Not at hs
    obtain ⟨j,hj,he⟩ := hs
    exact Or.inl (transverse_zero c hj he t)

end Milton.P8
