import Milton.P8.Stationary
import Milton.P8.Schur

/-! Sequential layering for a common moment. The state keeps track of
unallocated volume v and an unnormalized sum N of weighted direction
projections. Appending a convex combination is implemented by appending
its two children in succession. Zero weights require no layering step. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {D R M N : Tensor d} {v a t f : ℝ}
namespace IdealLayer

def system (N : Tensor d) (v : ℝ) : Tensor d :=
  N + v • ContinuousLinearMap.id ℝ (V d)

def law (R N : Tensor d) (v : ℝ) : Tensor d :=
  R.comp ((ContinuousLinearMap.id ℝ (V d) - v • (system N v).inverse).comp R)

theorem system_apply (N : Tensor d) (v : ℝ) (x : V d) : system N v x = N x + v • x := rfl

theorem system_pd (hn : psd N) (hv : 0 < v) : pd (system N v) :=
  psd_add_pd hn (pd_smul hv pd_id)

theorem law_apply (R N : Tensor d) (v : ℝ) (F : V d) :
    law R N v F = R (R F - v • (system N v).inverse (R F)) := rfl

theorem law_symm (hr : selfAdj R) (hn : psd N) (hv : 0 < v) : selfAdj (law R N v) := by
  have hk := (inverse_pd (system_pd hn hv)).1
  intro x y
  rw [law_apply, law_apply, hr x, ← hr _ y, inner_sub_right, inner_sub_left,
    v_inner_smul_right, v_inner_smul_left, hk]

theorem law_value (hn : psd N) (hv : 0 < v) {F h : V d}
    (hh : R F = N h + v • h) : law R N v F = R (N h) := by
  have he : R F = system N v h := hh
  rw [law_apply, he, inverse_apply (system_pd hn hv), system_apply, add_sub_cancel_right]

theorem law_start (R : Tensor d) : law R 0 1 = 0 := by
  apply ContinuousLinearMap.ext
  intro F
  rw [law_value psd_zero one_pos (h := R F) (by simp)]
  simp

theorem law_end (hm : psd M) (hf : 0 < f) (hf1 : f < 1) :
    law R (f • M) (1-f) = upper R f M := by
  apply ContinuousLinearMap.ext
  intro F
  let h := (system (f • M) (1-f)).inverse (R F)
  have he : shifted M f (f • h) = R F := by
    have hid := apply_inverse (system_pd (psd_smul hf.le hm) (sub_pos.mpr hf1)) (R F)
    change system (f • M) (1-f) h = R F at hid
    rw [system_apply, smul_apply] at hid
    rw [shifted, add_apply, map_smul, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, ratio, div_mul_cancel₀ _ hf.ne']
    exact hid
  have hh : (shifted M f).inverse (R F) = f • h := by
    rw [← he, inverse_apply (shifted_pd hm hf hf1)]
  rw [law_apply, upper_apply, hh, smul_smul, ratio, div_mul_cancel₀ _ hf.ne']

theorem step_stationary (hR : root D R) (hn : psd N)
    (hv : 0 < v) (ha : 0 ≤ a) (hav : a < v) (ht : t*v = v-a) (n : X d)
    (F : V d) :
    ∃ j, layerStationary (jump p n) (law R N v) D
      (law R (N + a • direction p R n) (v-a)) t F j := by
  let M := direction p R n
  let L := (jump p n).map R.toLinearMap
  let h := (system (N + a • M) (v-a)).inverse (R F)
  have hh : R F = (N + a • M) h + (v-a) • h :=
    (apply_inverse (system_pd (psd_add hn (psd_smul ha (direction_psd _ _ _)))
      (sub_pos.mpr hav)) (R F)).symm
  have hm : M h ∈ Lᗮ := Lᗮ.starProjection_apply_mem _
  have hp : h - M h ∈ L := by
    have hq : M h = h - L.starProjection h := Submodule.starProjection_orthogonal_val _
    rw [hq, sub_sub_cancel]
    exact L.starProjection_apply_mem _
  obtain ⟨u,hu,hru⟩ := hp
  change R u = h - M h at hru
  let j := v • u
  have hj : R j = v • (h - M h) := by rw [show j = v • u from rfl,map_smul,hru]
  have ht' : (1-t)*v = a := by linarith
  have h1 : law R N v (F + (1-t) • j) = R (N h) := by
    apply law_value hn hv
    rw [map_add, map_smul, hh, hj, smul_smul, ht', add_apply, smul_apply,
      sub_smul, smul_sub]
    abel
  have h2 : D (F - t • j) = R (N h + v • M h) := by
    rw [← hR.2, map_sub R F, map_smul, hh, hj, smul_smul, ht, add_apply,
      smul_apply, smul_sub, sub_smul v a (M h)]
    congr 1
    abel
  refine ⟨j,(jump p n).smul_mem _ hu,?_,?_⟩
  · rw [h1, h2, map_add, map_smul]
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hor := (L.mem_orthogonal _).mp hm _ (show R z ∈ L from ⟨z,hz,rfl⟩)
    rw [inner_sub_right, inner_add_right, v_inner_smul_right, hR.1.1 z (M h), hor]
    ring
  · rw [h1, h2, law_value (psd_add hn (psd_smul ha (direction_psd _ _ _)))
      (sub_pos.mpr hav) hh, add_apply, smul_apply, map_add, map_smul, map_add,
      map_smul, smul_add, smul_smul, ht', sub_smul, one_smul]
    abel

/-- The moment can be appended with any admissible weight to any
previously realized state. -/
def Admissible (p : Phase) (D R M : Tensor d) : Prop :=
  psd M ∧ ∀ (N : Tensor d) (v a : ℝ), psd N → 0 ≤ a → a < v →
    Layers p D (1-v) (law R N v) →
    Layers p D (1-(v-a)) (law R (N + a • M) (v-a))

theorem direction_admissible (hD : pd D) (hR : root D R) {n : X d} (hn : unitNormal n) :
    Admissible p D R (direction p R n) := by
  refine ⟨direction_psd _ _ _,?_⟩
  intro N v a hN ha hav hprev
  rcases ha.eq_or_lt with ha | ha
  · have hz : (0 : ℝ) • direction p R n = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [smul_apply,zero_smul]
      rfl
    rw [← ha,hz,add_zero,sub_zero]
    exact hprev
  have hv := ha.trans hav
  let t := (v-a)/v
  have ht : 0 < t := div_pos (sub_pos.mpr hav) hv
  have ht' : t < 1 := (div_lt_one hv).mpr (sub_lt_self v ha)
  have htv : t*v = v-a := div_mul_cancel₀ _ hv.ne'
  have hu := law_symm hR.1.1 (psd_add hN (psd_smul ha.le (direction_psd p R n)))
    (sub_pos.mpr hav)
  have hstep := (layer_stationary_iff_minimum (jump p n)
    (Layers.psd hD hprev) (pd_psd hD) hu ht ht').mp
      (step_stationary hR hN hv ha.le hav htv n)
  rw [show 1-(v-a) = t*(1-v)+(1-t) by linarith only [htv]]
  exact Layers.step hprev ht ht' hn hu hstep

theorem admissible_convex (p : Phase) (D R : Tensor d) :
    Convex ℝ {M | Admissible p D R M} := by
  intro M hM N hN α β hα hβ hsum
  refine ⟨psd_add (psd_smul hα hM.1) (psd_smul hβ hN.1),?_⟩
  intro B v a hB ha hav hprev
  have hab : a*α + a*β = a := by rw [← mul_add, hsum, mul_one]
  have ha₁ := mul_nonneg ha hα
  have ha₂ := mul_nonneg ha hβ
  have hstep := hM.2 B v (a*α) hB ha₁ (by linarith) hprev
  have hstep' := hN.2 _ _ (a*β) (psd_add hB (psd_smul ha₁ hM.1))
    ha₂ (by linarith) hstep
  have hcombo : (a*α) • M + (a*β) • N = a • (α • M + β • N) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, smul_apply, smul_add, smul_smul]
  rw [sub_sub, hab, add_assoc, hcombo] at hstep'
  exact hstep'

theorem admissible_of_moment (hD : pd D) (hR : root D R) (hm : M ∈ moments p R) :
    Admissible p D R M := by
  refine convexHull_min ?_ (admissible_convex _ _ _) hm
  rintro _ ⟨n,hn,rfl⟩
  exact direction_admissible hD hR hn

end IdealLayer

/-- Every common moment yields the stated ideal layer tensor and the
exact proportion. The joint realization is a separate analytic step. -/
theorem upper_layers (hD : pd D) (hR : root D R) (hm : M ∈ moments p R)
    (hf : 0 < f) (hf1 : f < 1) : Layers p D f (upper R f M) := by
  have hstart : Layers p D (1-1) (IdealLayer.law R 0 1) := by
    rw [IdealLayer.law_start, sub_self]
    exact Layers.start
  have h := (IdealLayer.admissible_of_moment hD hR hm).2 0 1 f
    psd_zero hf.le hf1 hstart
  rw [sub_sub_cancel, zero_add, IdealLayer.law_end (moment_psd hm) hf hf1] at h
  exact h

end Milton.P8
