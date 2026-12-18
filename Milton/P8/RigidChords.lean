import Milton.P8.RigidTraces
import Mathlib.Tactic.Module

/-!
Pointwise strain and the longitudinal chord identity. For weak fields
these calculations are applied only after periodic smoothing. On the
recovery side, local agreement with a rigid motion gives the exact
vanishing strain for a Lipschitz correction.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

variable {d : ℕ} {H : V d} {A : X d →L[ℝ] X d} {F : Set (X d)}
variable {w : X d → X d} {x y : X d}

def columns (A : X d →L[ℝ] X d) : Array₂ d :=
  fun i j => A (Pi.single j 1) i

theorem columns_add (A B : X d →L[ℝ] X d) :
    columns (A+B) = columns A + columns B := rfl

theorem spin_iff : Spin A ↔ sym (columns A) = 0 := by
  constructor
  · intro h
    ext ⟨i,j⟩
    have he := h (Pi.single i 1 + Pi.single j 1)
    rw [add_dotProduct,map_add,dotProduct_add (Pi.single i 1),dotProduct_add (Pi.single j 1),
      h (Pi.single i 1),h (Pi.single j 1),zero_add,add_zero,single_dotProduct,single_dotProduct,
      one_mul,one_mul] at he
    change (A (Pi.single j 1) i + A (Pi.single i 1) j) / 2 = 0
    rw [he,zero_div]
  · intro h x
    have hs (i j : Fin d) : A (Pi.single j 1) i + A (Pi.single i 1) j = 0 := by
      have he := congrArg (coeff i j) h
      change (A (Pi.single j 1) i + A (Pi.single i 1) j) / 2 = 0 at he
      linarith
    let B (i j : Fin d) := x i * (x j * A (Pi.single j 1) i)
    have hf : dotProduct x (A x) = ∑ i, ∑ j, B i j := by
      conv_lhs => arg 2; rw [← single_decomposition x,map_sum]
      simp only [dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,B]
    have hz : (∑ i, ∑ j, (B i j + B j i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      unfold B
      rw [← mul_assoc,← mul_assoc,mul_comm (x j),← mul_add,hs,mul_zero]
    simp only [Finset.sum_add_distrib] at hz
    rw [Finset.sum_comm (f := fun i j => B j i)] at hz
    linarith only [hf,hz]

theorem columns_stretch (H : V d) : sym (columns (stretchMap H)) = H := by
  have he (i j : Fin d) : stretchMap H (Pi.single j 1) i = H.val (i,j) :=
    dotProduct_single_one (fun k => H.val (i,k)) j
  ext ⟨i,j⟩
  change (stretchMap H (Pi.single j 1) i + stretchMap H (Pi.single i 1) j) / 2 =
    H.val (i,j)
  rw [he,he,H.property i j]
  ring

theorem strain_zero_iff (H : V d) (A : X d →L[ℝ] X d) :
    H + sym (columns A) = 0 ↔ Spin (stretchMap H + A) := by
  rw [spin_iff,columns_add,sym_add,columns_stretch]

theorem exact_strain (hr : ExactRigid (trivialBasis d) F (total H w)) :
    ∀ᵐ x ∂volume, x ∈ F → H + sym (jac w x) = 0 := by
  filter_upwards [hr] with x hx hf
  obtain ⟨m,hm⟩ := hx hf
  have he : w =ᶠ[𝓝 x] fun y => m y - stretch H y := by
    filter_upwards [hm] with y hy
    have h : stretch H y + w y = m.base + m.rot y := hy.2
    rw [← h,add_sub_cancel_left]
  have hder : HasFDerivAt (fun y => m y - stretch H y) (m.rot - stretchMap H) x :=
    (m.rot.hasFDerivAt.const_add m.base).sub (stretchMap H).hasFDerivAt
  apply (strain_zero_iff H (fderiv ℝ w x)).mpr
  rw [he.fderiv_eq,hder.fderiv,add_sub_cancel]
  exact m.skew

def dotMap (x : X d) : X d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProduct x
      map_add' := dotProduct_add x
      map_smul' := fun a y => dotProduct_smul a x y }

theorem smooth_chord (hs : ContDiff ℝ ∞ w)
    (he : ∀ z ∈ segment ℝ x y, H + sym (jac w z) = 0) :
    dotProduct (x-y) (total H w x - total H w y) = 0 := by
  let v := x-y
  let ℓ : ℝ → X d := fun t => y + t • v
  let f := dotMap v ∘ (total H w ∘ ℓ)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have ht' : ℓ t ∈ segment ℝ x y := by
      rw [segment_symm,segment_eq_image]
      exact ⟨t,ht,by unfold ℓ v; module⟩
    have hz := (strain_zero_iff H (fderiv ℝ w (ℓ t))).mp (he _ ht') v
    have hℓ : HasDerivAt ℓ v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    have hu : HasFDerivAt (total H w) (stretchMap H + fderiv ℝ w (ℓ t)) (ℓ t) :=
      (stretchMap H).hasFDerivAt.add ((hs.differentiable (by simp) _).hasFDerivAt)
    have ha := (dotMap v).hasFDerivAt.comp_hasDerivAt t (hu.comp_hasDerivAt t hℓ)
    change dotMap v ((stretchMap H + fderiv ℝ w (ℓ t)) v) = 0 at hz
    rw [hz] at ha
    exact ha
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hf t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hf t ht).deriv,norm_zero])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul] at hm
  replace hm := norm_eq_zero.mp (le_antisymm hm (norm_nonneg _))
  have he₀ : ℓ 0 = y := by simp [ℓ]
  have he₁ : ℓ 1 = x := by simp [ℓ,v]
  simp only [f,Function.comp_apply,he₁,he₀] at hm
  rw [dotProduct_sub]
  exact hm

theorem smooth_limit {v : ℕ → X d → X d}
    (hs : ∀ n, ContDiff ℝ ∞ (v n))
    (hw : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (he : ∀ K : Set (X d), IsCompact K → K ⊆ interior F →
      ∀ᶠ n in atTop, ∀ z ∈ K, H + sym (jac (v n) z) = 0) :
    Longitudinal F (total H w) := by
  refine ⟨{x | Tendsto (fun n => v n x) atTop (𝓝 (w x))},hw,?_⟩
  intro x hx y hy hxy
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have h : ∀ᶠ n in atTop, dotMap (x-y) (total H (v n) x - total H (v n) y) = 0 :=
    (he _ hc hxy).mono fun n hn => smooth_chord (hs n) hn
  have ht (z : X d) (hz : Tendsto (fun n => v n z) atTop (𝓝 (w z))) :
      Tendsto (fun n => total H (v n) z) atTop (𝓝 (total H w z)) :=
    tendsto_const_nhds.add hz
  exact tendsto_nhds_unique (((dotMap (x-y)).continuous.tendsto _).comp
    ((ht x hx).sub (ht y hy))) (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

theorem small_increments {G : X d → Array₂ d} {c : Cell d} (hw : weakGradient c w G)
    (i : Fin d) (ha : ∀ (q : X d) (η : ℝ), 0 < η → ∃ v : X d → X d,
      ContDiff ℝ ∞ v ∧ periodic c.lattice v ∧
      (∫ x, (row q i (jac v x) - row q i (G x))^2 ∂c.avg) ≤ η) :
    SmallIncrements c (fun x => w x i) := by
  intro q η hη
  obtain ⟨v,hv,hp,he⟩ := ha q η hη
  refine ⟨fun x => v x i,(continuous_apply i).comp hv.continuous,
    fun n x => congrFun (hp n x) i,?_⟩
  intro t
  have h := weakGradient_add hw
    (weakGradient_smul (weakGradient_smooth c (hv.of_le (by simp)) hp) (-1))
  rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at h
  constructor
  · have hm := memLp_coord h.2.2.1 i
    have ht := shifted_mem (L := c.lattice) (fun n x => congrFun (h.1 n x) i) hm (t • q)
    exact (ht.sub hm).integrable_sq
  · apply (translation_bound_smul h t q i).trans
    rw [mul_comm η]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp_rw [sub_sq_comm (row q i (jac v _))] at he
    simpa only [Pi.sub_apply,map_sub] using he

end Milton.P8.Rigid
