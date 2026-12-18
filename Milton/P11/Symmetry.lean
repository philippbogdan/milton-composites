import Milton.P11.Incompressible
import Milton.P11.Orbit
import Milton.Common.ElasticCoeff

/-! Rotation on full-cell Sobolev displacements. -/
noncomputable section
namespace Milton.P11

open Milton.Elastic Milton.P8 MeasureTheory Filter Set
open scoped InnerProductSpace Topology ContDiff

private def vec (G : Array₂ 2) (u : X 2) : X 2 :=
  fun i => G i 0 * u 0 + G i 1 * u 1

private def rotateG : Array₂ 2 →L[ℝ] Array₂ 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun G i j => turn (vec G (turn.symm (Pi.single j 1))) i
    map_add' := by
      intro G H
      have he (u) : vec (G+H) u = vec G u + vec H u := by
        ext i
        simp only [vec, Pi.add_apply]
        ring
      ext i j
      simp only [he, map_add, Pi.add_apply]
    map_smul' := by
      intro a G
      have he (u) : vec (a • G) u = a • vec G u := by
        ext i
        simp only [vec, Pi.smul_apply, smul_eq_mul]
        ring
      ext i j
      simp only [he, map_smul, Pi.smul_apply, RingHom.id_apply] }

private theorem rotateG_apply (G : Array₂ 2) (i j : Fin 2) :
    rotateG G i j = turn (vec G (turn.symm (Pi.single j 1))) i := rfl

/-- Physical conjugation by the direct rotation through 120 degrees. -/
def rotateV : V 2 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => sym (rotateG (fun i j => F.val (i,j)))
    map_add' := by
      intro F H
      exact map_add ((symMap 2).comp rotateG) (fun i j => F.val (i,j)) (fun i j => H.val (i,j))
    map_smul' := by
      intro a F
      exact map_smul ((symMap 2).comp rotateG) a (fun i j => F.val (i,j)) }

private theorem sym_entry (G : Array₂ 2) (i j : Fin 2) :
    (sym G).val (i,j) = (G i j + G j i)/2 := rfl

theorem rotateV_def (F : V 2) :
    rotateV F = sym (rotateG (fun i j => F.val (i,j))) := rfl

private theorem rotate_sym (G : Array₂ 2) :
    sym (rotateG G) = rotateV (sym G) := by
  rw [rotateV_def]
  apply plane_ext <;>
    simp [sym_entry, rotateG_apply, turn_apply, turn_inv, vec] <;> ring

theorem rotate_eye : rotateV (eye 2) = eye 2 := by
  rw [rotateV_def]
  apply plane_ext <;>
    simp [sym_entry, rotateG_apply, turn_apply, turn_inv, vec] <;>
    ring_nf <;> rw [sqrt3_sq] <;> ring

theorem rotate_shear (a b : ℝ) :
    rotateV (shear a b) =
      shear ((-a + Real.sqrt 3*b)/2) ((-b - Real.sqrt 3*a)/2) := by
  rw [rotateV_def]
  apply plane_ext <;>
    simp [sym_entry, rotateG_apply, turn_apply, turn_inv, vec] <;>
    ring_nf <;> rw [sqrt3_sq] <;> ring

theorem rotate_trace (F : V 2) : trace (rotateV F) = trace F := by
  have ht : ∀ a b (t : ℝ), trace (rotateV (shear a b + t • eye 2)) = trace (shear a b + t • eye 2) := by
    intro a b t
    rw [map_add, map_smul, rotate_eye, rotate_shear]
    simp only [← eye_inner, inner_add_right]
    simp only [eye_inner, trace_shear]
  rw [plane_decomp F]
  exact ht _ _ _

theorem rotate_sq (F : V 2) : ⟪rotateV F,rotateV F⟫_ℝ = ⟪F,F⟫_ℝ := by
  have ht : ∀ a b (t : ℝ),
      ⟪rotateV (shear a b + t • eye 2),rotateV (shear a b + t • eye 2)⟫_ℝ =
        ⟪shear a b + t • eye 2,shear a b + t • eye 2⟫_ℝ := by
    intro a b t
    rw [map_add, map_smul, rotate_eye, rotate_shear]
    simp only [inner_add_left, inner_add_right, tensor_inner_smul_left, tensor_inner_smul_right,
      shear_inner, inner_eye, eye_inner, trace_shear]
    ring_nf
    rw [sqrt3_sq]
    ring
  rw [plane_decomp F]
  exact ht _ _ _

variable {c : Cell 2} {w : X 2 → X 2} {G : X 2 → Array₂ 2} {φ : X 2 → ℝ}

private theorem scalar_pair {u : X 2 → ℝ} {v : X 2 → X 2}
    (hu : MemLp u 2 c.avg) (hv : MemLp v 2 c.avg) (i : Fin 2) :
    (∫ x, u x • v x ∂c.avg) i = ∫ x, v x i * u x ∂c.avg := by
  let L : X 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : Integrable (fun x => u x • v x) c.avg :=
    memLp_one_iff_integrable.mp (hu.smul hv)
  change L (∫ x, u x • v x ∂c.avg) = _
  rw [← L.integral_comp_comm h]
  simp [L, mul_comm]

private theorem matrix_pair {u : X 2 → ℝ}
    (hu : MemLp u 2 c.avg) (hG : MemLp G 2 c.avg) (i j : Fin 2) :
    (∫ x, u x • G x ∂c.avg) i j = ∫ x, G x i j * u x ∂c.avg := by
  let L : Array₂ 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : X 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
  have h : Integrable (fun x => u x • G x) c.avg :=
    memLp_one_iff_integrable.mp (hu.smul hG)
  change L (∫ x, u x • G x ∂c.avg) = _
  rw [← L.integral_comp_comm h]
  simp [L, mul_comm]

private theorem weak_direction (hw : weakGradient c w G)
    (hs : ContDiff ℝ ∞ φ) (hp : periodic c.lattice φ) (u : X 2) :
    vec (∫ x, φ x • G x ∂c.avg) u = -(∫ x, fderiv ℝ φ x u • w x ∂c.avg) := by
  have hφ := memLp_continuous c hs.continuous
  have hd (v : X 2) : MemLp (fun x => fderiv ℝ φ x v) 2 c.avg :=
    memLp_continuous c ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have he (x : X 2) : fderiv ℝ φ x u = fderiv ℝ φ x (Pi.single 0 1)*u 0 +
      fderiv ℝ φ x (Pi.single 1 1)*u 1 := by
    have hv : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv => lhs; rw [hv]
    simp [mul_comm]
  have hj (i : Fin 2) (v : X 2) (a : ℝ) :
      Integrable (fun x => w x i * fderiv ℝ φ x v * a) c.avg :=
    ((memLp_coord hw.2.2.1 i).integrable_mul (hd v)).mul_const a
  ext i
  rw [Pi.neg_apply, scalar_pair (hd u) hw.2.2.1 i]
  simp only [vec, matrix_pair hφ hw.2.2.2.1, hw.2.2.2.2 φ hs hp, he,
    mul_add, ← mul_assoc]
  rw [integral_add (hj i _ _) (hj i _ _), integral_mul_const, integral_mul_const]
  ring

private theorem weighted_pull (hc : c.lattice = tri)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X 2 → E} (hφ : Continuous φ) (hp : periodic c.lattice φ)
    (hf : MemLp f 2 c.avg) (hf' : periodic c.lattice f) (T : E →L[ℝ] E) :
    (∫ x, φ x • T (f (turn.symm x)) ∂c.avg) =
      T (∫ x, φ (turn x) • f x ∂c.avg) := by
  have ht := memLp_continuous c (hφ.comp turn.continuous)
  have hi : Integrable (fun x => φ (turn x) • f x) c.avg :=
    memLp_one_iff_integrable.mp (ht.smul hf)
  rw [← T.integral_comp_comm hi]
  rw [hc] at hp hf'
  have hh : periodic tri (fun x => T (φ (turn x) • f x)) := by
    intro n x
    have hk : φ (turn (x + tri (fun i => ↑(n i)))) = φ (turn x) :=
      periodic_turn hp n x
    simp only [hk, hf' n x]
  rw [Cell.avg, hc, ← integral_turn_inv hh]
  simp only [turn.apply_symm_apply, map_smul]

private theorem rotate_weak (hc : c.lattice = tri) (hw : weakGradient c w G) :
    weakGradient c (fun x => turn (w (turn.symm x))) (fun x => rotateG (G (turn.symm x))) := by
  have hp := hw.1
  have hG := hw.2.1
  rw [hc] at hp hG
  have hA : c.avg = periodMeasure tri := congrArg periodMeasure hc
  have hm {E : Type} [NormedAddCommGroup E] {f : X 2 → E}
      (hf : periodic tri f) (h : MemLp f 2 c.avg) : MemLp (f ∘ turn.symm) 2 c.avg := by
    rw [hA] at h ⊢
    exact memLp_turn_inv hf h
  have hm₁ := memLp_clm (hm hp hw.2.2.1) turn.toContinuousLinearMap
  have hm₂ := memLp_clm (hm hG hw.2.2.2.1) rotateG
  refine ⟨?_,?_,hm₁,hm₂,?_⟩
  · rw [hc]
    exact fun n x => congrArg turn (periodic_turn_inv hp n x)
  · rw [hc]
    exact fun n x => congrArg rotateG (periodic_turn_inv hG n x)
  intro φ hs hφ i j
  let u : X 2 := Pi.single j 1
  let g := fun x => fderiv ℝ φ x u
  have hg : Continuous g := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg' : periodic c.lattice g := by
    intro n x
    unfold g
    rw [periodic_fderiv (hs.differentiable (by simp)) hφ n x]
  have hφ' : periodic c.lattice (φ ∘ turn) := by
    rw [hc] at hφ ⊢
    exact periodic_turn hφ
  have ht : ContDiff ℝ ∞ (φ ∘ turn) := hs.comp turn.contDiff
  have he (x : X 2) : fderiv ℝ (φ ∘ turn) x (turn.symm u) = g (turn x) := by
    rw [fderiv_comp x ((hs.differentiable (by simp)) _) (turn.differentiable x)]
    rw [turn.hasFDerivAt.fderiv]
    simp [g]
  change (∫ x, rotateG (G (turn.symm x)) i j * φ x ∂c.avg) =
    -(∫ x, turn (w (turn.symm x)) i * g x ∂c.avg)
  erw [← matrix_pair (memLp_continuous c hs.continuous) hm₂ i j,
    ← scalar_pair (memLp_continuous c hg) hm₁ i,
    weighted_pull hc hs.continuous hφ hw.2.2.2.1 hw.2.1 rotateG,
    weighted_pull hc hg hg' hw.2.2.1 hw.1 turn.toContinuousLinearMap,
    rotateG_apply]
  have h := weak_direction hw ht hφ' (turn.symm u)
  simp only [Function.comp_apply, he] at h
  rw [h, map_neg, Pi.neg_apply]
  rfl

/-- The hypothesis refers to the actual periodic solid. -/
def SymmetricCell (c : Cell 2) : Prop :=
  c.lattice = tri ∧ ∀ x, turn x ∈ c.solid ↔ x ∈ c.solid

theorem SymmetricCell.back (hc : SymmetricCell c) (x : X 2) :
    turn.symm x ∈ c.solid ↔ x ∈ c.solid := by
  simpa using (hc.2 (turn.symm x)).symm

theorem SymmetricCell.trial (hc : SymmetricCell c) {F : V 2} {z : Field 2}
    (hz : Trial c F z) : Trial c (rotateV F) (fun x => rotateV (z (turn.symm x))) := by
  obtain ⟨⟨⟨hp,hm,hi⟩,w,G,hw,he⟩,htr⟩ := hz
  have ha : c.avg = periodMeasure tri := congrArg periodMeasure hc.1
  have hg := hw.2.1
  have hs := c.repeats
  rw [hc.1] at hp hg hs
  have hR : MemLp (z ∘ turn.symm) 2 c.avg := by
    rw [ha] at hm ⊢
    exact memLp_turn_inv hp hm
  refine ⟨⟨⟨?_,memLp_clm hR rotateV,?_⟩,_,_,rotate_weak hc.1 hw,?_⟩,?_⟩
  · rw [hc.1]
    exact fun n x => congrArg rotateV (periodic_turn_inv hp n x)
  · change (∫ x, rotateV ((z ∘ turn.symm) x) ∂c.avg) = rotateV F
    rw [rotateV.integral_comp_comm (hR.integrable (by norm_num))]
    rw [ha] at hi ⊢
    simp only [Function.comp_apply, integral_turn_inv hp, hi]
  · rw [ha] at he ⊢
    have hper : periodic tri (fun x => z x = F + sym (G x)) := by
      intro n x
      simp only [hp n x, hg n x]
    filter_upwards [ae_turn_inv hper he] with x hx
    rw [hx, map_add, rotate_sym]
  · rw [ha] at htr ⊢
    have hper : periodic tri (fun x => x ∈ c.solid → trace (z x) = 0) := by
      intro n x
      simp only [hs n x, hp n x]
    filter_upwards [ae_turn_inv hper htr] with x hx h
    rw [rotate_trace]
    exact hx ((hc.back _).mpr h)

theorem SymmetricCell.cost (hc : SymmetricCell c) {z : Field 2} (hp : periodic c.lattice z) :
    P11.cost c (fun x => rotateV (z (turn.symm x))) = P11.cost c z := by
  let f := c.solid.indicator fun x => ⟪z x,z x⟫_ℝ
  have hf : periodic tri f := by
    rw [← hc.1]
    intro n x
    have h : (x + c.lattice (fun i => ↑(n i)) ∈ c.solid) ↔ x ∈ c.solid :=
      Iff.of_eq (c.repeats n x)
    by_cases hx : x ∈ c.solid
    · simp only [f, indicator_of_mem hx, indicator_of_mem (h.mpr hx), hp n x]
    · simp only [f, indicator_of_notMem hx, indicator_of_notMem (mt h.mp hx)]
  have ha : c.avg = periodMeasure tri := congrArg periodMeasure hc.1
  have hs : NullMeasurableSet c.solid c.avg := c.measurable
  unfold P11.cost
  rw [← integral_indicator₀ hs, ← integral_indicator₀ hs, ha]
  change _ = ∫ x, f x ∂periodMeasure tri
  rw [← integral_turn_inv hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ c.solid
  · simp only [f, indicator_of_mem hx, indicator_of_mem ((hc.back x).mpr hx), rotate_sq]
  · simp only [f, indicator_of_notMem hx, indicator_of_notMem (mt (hc.back x).mp hx)]

theorem SymmetricCell.thirdTurn (hc : SymmetricCell c) (hf : Free c) :
    ThirdTurn (value c) := by
  intro a b
  rw [← rotate_shear]
  apply (hf.glb _).2
  rintro _ ⟨z,hz,rfl⟩
  exact (hf.le (hc.trial hz)).trans_eq (hc.cost hz.1.1.1)

theorem answer_of_tri (hc : SymmetricCell c) (hf : Free c) (hs : Stiff c) : Answer :=
  answer_of_cell hf hs (hc.thirdTurn hf)

end Milton.P11
