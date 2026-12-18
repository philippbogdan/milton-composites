import Milton.P9.AffineStress

/-! Weak gradients transform by the same congruence as smooth ones.
Apply the defining integration-by-parts identity twice by linearity,
first to a general derivative direction, then to a general component.
This also transports stresses whose only regularity is square integrability. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds Milton.P8 MeasureTheory
open scoped Matrix InnerProductSpace ContDiff

variable {d : ℕ} {A B : Mat d} {c c' : Cell d}
  {w : X d → X d} {G : X d → Array₂ d} {φ : X d → ℝ}

private theorem weighted_identity {f g : X d → X d} {a b : X d → ℝ}
    (hf : ∀ i, Integrable (fun x => f x i * a x) c.avg)
    (hg : ∀ i, Integrable (fun x => g x i * b x) c.avg)
    (h : ∀ i, (∫ x, f x i * a x ∂c.avg) = -(∫ x, g x i * b x ∂c.avg)) (v : X d) :
    (∫ x, (∑ i, v i * f x i) * a x ∂c.avg) =
      -(∫ x, (∑ i, v i * g x i) * b x ∂c.avg) := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul (v i)),
    integral_finsetSum _ (fun i _ => (hg i).const_mul (v i)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,integral_const_mul,h,mul_neg]

private theorem weak_direction (hw : weakGradient c w G) (hc : ContDiff ℝ ∞ φ)
    (hp : periodic c.lattice φ) (k : Fin d) (v : X d) :
    (∫ x, (∑ l, v l * G x k l) * φ x ∂c.avg) =
      -(∫ x, w x k * fderiv ℝ φ x v ∂c.avg) := by
  have hm := memLp_continuous c hc.continuous
  have hd (l : Fin d) : MemLp (partialX l φ) 2 c.avg :=
    memLp_continuous c ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
  have he (x : X d) : w x k * fderiv ℝ φ x v = (∑ l, v l * partialX l φ x) * w x k := by
    rw [fderiv_eq_sum_partialX,mul_comm]
  simp only [he]
  apply weighted_identity (c := c) (f := fun x => G x k) (a := φ)
    (g := fun x l => partialX l φ x) (b := fun x => w x k) _ _ _ v
  · exact fun i => (memLp_entry hw.2.2.2.1 k i).integrable_mul hm
  · exact fun i => (hd i).integrable_mul (memLp_coord hw.2.2.1 k)
  · intro i
    simp only [partialX,mul_comm _ (w _ k)]
    exact hw.2.2.2.2 φ hc hp k i

theorem weak_matrix (hab : A*B = 1) (hw : weakGradient c w G) (hc : ContDiff ℝ ∞ φ)
    (hp : periodic c.lattice φ) (i j : Fin d) :
    (∫ x, congrGrad A (G x) i j * φ x ∂c.avg) =
      -(∫ x, mulVecCL Aᵀ (w x) i * fderiv ℝ φ x (physical hab (Pi.single j 1)) ∂c.avg) := by
  let v := physical hab (Pi.single j 1)
  have hm := memLp_continuous c hc.continuous
  have hd : MemLp (fun x => fderiv ℝ φ x v) 2 c.avg :=
    memLp_continuous c ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
  simp only [congrGrad_apply,mulVecCL_transpose]
  apply weighted_identity (c := c) (f := fun x k => ∑ l, A l j * G x k l) (a := φ)
    (g := w) (b := fun x => fderiv ℝ φ x v) _ _ _ (fun k => A k i)
  · intro k
    simp only [Finset.sum_mul,mul_assoc]
    exact integrable_finsetSum _ fun l _ =>
      ((memLp_entry hw.2.2.2.1 k l).integrable_mul hm).const_mul (A l j)
  · exact fun k => (memLp_coord hw.2.2.1 k).integrable_mul hd
  · intro k
    have h := weak_direction hw hc hp k v
    simpa only [v,physical_basis] using h

theorem weak_pull (hab : A*B = 1) (he : c'.lattice = c.lattice.trans (physical hab))
    (hw : weakGradient c' w G) :
    weakGradient c (pullDisp A w) (fun x => congrGrad A (G (physical hab x))) := by
  obtain ⟨hp,hq,hm,hn,hgrad⟩ := hw
  have hw : weakGradient c' w G := ⟨hp,hq,hm,hn,hgrad⟩
  unfold Cell.avg at hm hn
  rw [he] at hp hq hm hn
  refine ⟨periodic_back _ hp (mulVecCL Aᵀ),periodic_back _ hq (congrGrad A),
    (memLp_back _ hm).continuousLinearMap_comp (mulVecCL Aᵀ),
    (memLp_back _ hn).continuousLinearMap_comp (congrGradCL A),?_⟩
  intro φ hφ hper i j
  let ψ := fun x => φ ((physical hab).symm x)
  have hc : ContDiff ℝ ∞ ψ := hφ.comp (physical hab).symm.toContinuousLinearMap.contDiff
  have hq' : periodic c'.lattice ψ := by
    rw [he]
    exact periodic_trans _ hper id
  have ht := weak_matrix hab hw hc hq' i j
  have hval (x : X d) : ψ (physical hab x) = φ x := by
    simp [ψ]
  have hd (x : X d) : fderiv ℝ ψ (physical hab x) (physical hab (Pi.single j 1)) =
      fderiv ℝ φ x (Pi.single j 1) := by
    have h : HasFDerivAt ψ
        ((fderiv ℝ φ ((physical hab).symm (physical hab x))).comp
          (physical hab).symm.toContinuousLinearMap) (physical hab x) :=
      ((hφ.differentiable (by simp)) _).hasFDerivAt.comp _
        (physical hab).symm.toContinuousLinearMap.hasFDerivAt
    rw [h.fderiv]
    simp
  unfold Cell.avg at ht
  rw [he,integral_trans,integral_trans] at ht
  simp only [hval,hd] at ht
  exact ht

theorem stress_push (hab : A*B = 1) (he : c'.lattice = c.lattice.trans (physical hab))
    {H : V d} {y : Field d} (hy : stress c H y) :
    stress c' (pullback Aᵀ H) (pushStress hab y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [he]
    exact pushStress_periodic hab hy.1.1
  · unfold Cell.avg
    rw [he]
    exact (memLp_trans _ hy.1.2.1).continuousLinearMap_comp (pullCLM Aᵀ)
  · unfold Cell.avg
    rw [he,pushStress_mean hab (hy.1.2.1.integrable (by norm_num)),← hy.1.2.2]
    rfl
  · intro w G hw
    have h := hy.2 _ _ (weak_pull hab he hw)
    unfold Cell.avg
    rw [he,integral_trans]
    simp only [pushStress_apply,← inner_transpose]
    simpa only [sym_congrGrad, Cell.avg] using h

end Milton.P9
