import Milton.P8.Short
import Milton.P8.Convergence
import Milton.P8.Dual
import Mathlib.Tactic.FieldSimp

/-! Rank-one descent in the positive definite cone. A continuous path
between a law and its one-mode compression, constrained by the two
quadratic inequalities, suffices to reach every smaller positive law. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set ContinuousLinearMap
open scoped InnerProductSpace

variable {d : ℕ} {A T B : Tensor d} {e : V d} {b : ℝ} {K : Set (Tensor d)}

theorem short_interval_apply (hA : pd A) (he : e ≠ 0)
    (hl : psd (B - short A e)) (hu : psd (A-B)) (x : V d) :
    (A-B) x = (⟪x,A e⟫_ℝ / quad A e) • (A-B) e := by
  have hv : short A e (adjusted A e x) = A (adjusted A e x) := by
    rw [← short_eq_apply_adjusted, adjusted, map_sub, map_smul, short_annihilates hA he,
      smul_zero, sub_zero]
  have h0 := hl.2 (adjusted A e x)
  rw [quad_sub, quad, quad, hv] at h0
  have hn : quad (A-B) (adjusted A e x) = 0 := by
    apply le_antisymm _ (hu.2 _)
    rw [quad_sub, quad, quad]
    linarith only [h0]
  have h := (quad_eq_zero_iff hu _).mp hn
  rw [adjusted, map_sub, map_smul, sub_eq_zero] at h
  exact h

theorem short_interval_eq (hA : pd A) (he : e ≠ 0)
    (hl : psd (B - short A e)) (hu : psd (A-B))
    (hb : quad B e = (1-b) * quad A e) :
    B = (1-b) • A + b • short A e := by
  have hs : selfAdj B := by simpa using selfAdj_sub hA.1 hu.1
  apply tensor_ext hs (selfAdj_add (selfAdj_smul _ hA.1)
    (selfAdj_smul _ (short_selfAdj hA.1 _)))
  intro x
  have hv : quad (A-B) x = (⟪x,A e⟫_ℝ / quad A e) ^ 2 * (quad A e - quad B e) := by
    rw [quad, short_interval_apply hA he hl hu x, v_inner_smul_right,
      ← mixed_comm hu.1 x e, short_interval_apply hA he hl hu x, v_inner_smul_right,
      ← quad, quad_sub]
    ring
  have hw : quad (short A e) x = quad A x - (⟪x,A e⟫_ℝ / quad A e) * ⟪x,A e⟫_ℝ := by
    rw [quad, short_apply, inner_sub_right, v_inner_smul_right]
    rfl
  rw [quad_sub, hb] at hv
  rw [quad_add, quad_smul, quad_smul, hw]
  have hq := (hA.2 e he).ne'
  field_simp at hv ⊢
  linarith only [hv]

theorem short_segment_mem {U : ℝ → Tensor d}
    (hA : pd A) (he : e ≠ 0) (hc : ContinuousOn U (Icc 0 1))
    (h0 : U 0 = A) (h1 : U 1 = short A e)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, U t ∈ K)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, psd (U t - short A e))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, psd (A - U t))
    (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) : (1-b) • A + b • short A e ∈ K := by
  have hq : ContinuousOn (fun t => quad (U t) e) (Icc 0 1) :=
    (continuous_quad e).comp_continuousOn hc
  have hh : (1-b) * quad A e ∈ Icc (quad (U 1) e) (quad (U 0) e) := by
    rw [h0, h1, show quad (short A e) e = 0 by rw [quad,short_annihilates hA he,inner_zero_right]]
    exact ⟨mul_nonneg (sub_nonneg.mpr hb.2) (pd_psd hA |>.2 _),
      mul_le_of_le_one_left (pd_psd hA |>.2 _) (sub_le_self _ hb.1)⟩
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' zero_le_one hq hh
  rw [← short_interval_eq hA he (hl t ht) (hu t ht) ht']
  exact hm t ht

theorem inverse_order (ha : pd A) (ht : pd T) (hle : psd (A-T)) :
    psd (T.inverse - A.inverse) := by
  apply (psd_sub_iff (inverse_pd ht).1 (inverse_pd ha).1).mpr
  intro H
  have h := fenchel ht (A.inverse H) H
  have h' := (psd_sub_iff ha.1 ht.1).mp hle (A.inverse H)
  unfold quad at h'
  rw [apply_inverse ha, real_inner_comm H (A.inverse H)] at h'
  rw [real_inner_comm H (A.inverse H)] at h
  unfold quad at h ⊢
  linarith only [h,h']

/-- Sherman-Morrison in the form used by the layer path. -/
theorem inverse_rankOne_segment (ha : pd A) (he : e ≠ 0) (hb : 0 ≤ b) :
    ∃ t ∈ Icc (0:ℝ) 1,
      (A.inverse + b • InnerProductSpace.rankOne ℝ e e).inverse =
        (1-t) • A + t • short A e := by
  let q := quad A e
  have hq : 0 < q := ha.2 _ he
  have hd : 0 < 1 + b*q := by positivity
  let t := b*q/(1+b*q)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hb hq.le) hd.le, (div_le_one hd).mpr (by linarith)⟩
  refine ⟨t,ht,?_⟩
  let W := A.inverse + b • InnerProductSpace.rankOne ℝ e e
  have hw : pd W := by
    unfold W
    rw [add_comm]
    exact psd_add_pd (psd_smul hb (rankOne_psd _)) (inverse_pd ha)
  apply ContinuousLinearMap.ext
  intro x
  have h1 : W (A x) = x + (b * ⟪x,A e⟫_ℝ) • e := by
    unfold W
    rw [add_apply, inverse_apply ha, smul_apply,
      rankOne_apply, smul_smul, mixed_comm ha.1 x e]
  have h2 : W (short A e x) = x - (⟪x,A e⟫_ℝ / q) • e := by
    unfold W
    rw [add_apply, smul_apply, rankOne_apply, short_perp ha he, zero_smul, smul_zero, add_zero,
      short_eq_apply_adjusted, inverse_apply ha]
    rfl
  have heq : (1-t) * (b * ⟪x,A e⟫_ℝ) = t * (⟪x,A e⟫_ℝ / q) := by
    unfold t
    field_simp
    ring
  rw [add_apply, smul_apply, smul_apply]
  apply pd_injective hw
  rw [apply_inverse hw, map_add, map_smul,
    map_smul, h1, h2, smul_add, smul_sub, smul_smul, smul_smul, heq, sub_smul, one_smul]
  abel

/-- Realize one spectral summand at a time, keeping all predecessors
strictly positive so each successive application of the release is legal. -/
theorem mem_of_psd_sub
    (hseg : ∀ A ∈ K, pd A → ∀ e : V d, ‖e‖ = 1 → ∀ b ∈ Icc (0:ℝ) 1,
      (1-b) • A + b • short A e ∈ K)
    (hA : A ∈ K) (ha : pd A) (ht : pd T) (hle : psd (A-T)) : T ∈ K := by
  obtain ⟨n,u,a,hpos,hdecomp⟩ := spectral_decomposition (inverse_order ha ht hle)
  let J := fun i => a i • InnerProductSpace.rankOne ℝ (u i) (u i)
  let W := fun s : Finset (Fin n) => A.inverse + ∑ i ∈ s, J i
  have hp (s : Finset (Fin n)) : pd (W s) := by
    unfold W
    rw [add_comm]
    exact psd_add_pd (sum_psd _ _ (fun i _ => psd_smul (hpos i) (rankOne_psd _)))
      (inverse_pd ha)
  have hm (s : Finset (Fin n)) : (W s).inverse ∈ K := by
    induction s using Finset.induction_on with
    | empty => simpa [W,inverse_inverse ha] using hA
    | @insert i s hi ih =>
      obtain ⟨b,hb,hval⟩ := inverse_rankOne_segment (inverse_pd (hp s))
        (u.orthonormal.ne_zero i) (hpos i)
      rw [inverse_inverse (hp s)] at hval
      have hstep : W (insert i s) = W s + J i := by
        simp only [W, Finset.sum_insert hi]
        abel
      rw [hstep]
      change (W s + a i • InnerProductSpace.rankOne ℝ (u i) (u i)).inverse ∈ K
      rw [hval]
      exact hseg _ ih (inverse_pd (hp s)) _ (u.orthonormal.norm_eq_one i) _ hb
  have hfinal : W Finset.univ = T.inverse := by
    change A.inverse + spectral u a = T.inverse
    rw [hdecomp, add_sub_cancel]
  simpa only [hfinal, inverse_inverse ht] using hm Finset.univ

end Milton.P8
