import Milton.Common.Mixable
import Milton.Common.Signed
import Milton.Common.Invariant

/-!
Isotropization with all four bounds on the same material. Minimize the
sum of the four readings subject to their initial upper bounds. A mixture
of the minimizer and any rotation must be optimal in every constant test.
The equality criterion for the dual energy then identifies the rotations.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8 Set
open scoped InnerProductSpace

variable {d : ℕ} {p u m : Pair d} {k : Frequency d} {t : ℝ}

theorem layerOK.bulk (hl : layerOK p u m k t) (σ : Sign) :
    bulkRead σ m ≤ t * bulkRead σ p + (1-t) * bulkRead σ u :=
  hl.mean σ (hydro d)

theorem layerOK.shear (hl : layerOK p u m k t) (B : Loads d) (σ : Sign) :
    shearRead B σ m ≤ t * shearRead B σ p + (1-t) * shearRead B σ u := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hl.mean σ (B.dev i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  unfold shearRead
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg (q d))).trans ?_
  exact le_of_eq (by ring)

theorem pick_pd (hp : inverses p.1 p.2) (σ : Sign) : pd (pick p σ) := by
  cases σ
  · exact hp.1
  · exact hp.2.1

theorem pick_sa (hp : inverses p.1 p.2) (σ : Sign) : selfAdj (pick p σ) :=
  (pick_pd hp σ).1

theorem Loads.psd_eq_zero (B : Loads d) {A : Tensor d} (ha : psd A)
    (hh : quad A (hydro d) = 0) (hs : ∑ i, quad A (B.dev i) = 0) : A = 0 := by
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => ha.2 (B.dev i))).mp hs
  have he (i : Fin (q d)) : A (B.dev i) = 0 :=
    (quad_eq_zero_iff ha _).mp (ht i (Finset.mem_univ _))
  apply ContinuousLinearMap.ext
  intro F
  change A F = 0
  rw [B.complete F]
  simp only [map_add, map_sum, map_smul, he, (quad_eq_zero_iff ha _).mp hh,
    smul_zero, Finset.sum_const_zero, add_zero]

private theorem exact_mean_of_equal_readings (hd : d = 2 ∨ d = 3) (B : Loads d)
    (hp : inverses p.1 p.2) (hu : inverses u.1 u.2) (hm : inverses m.1 m.2)
    (hl : layerOK p u m k t) (σ : Sign)
    (hh : bulkRead σ m = t * bulkRead σ p + (1-t) * bulkRead σ u)
    (hs : shearRead B σ m = t * shearRead B σ p + (1-t) * shearRead B σ u) :
    ∀ F, quad (pick m σ) F = t * quad (pick p σ) F + (1-t) * quad (pick u σ) F := by
  let A := t • pick p σ + (1-t) • pick u σ
  have hA : selfAdj A := selfAdj_add (selfAdj_smul _ (pick_sa hp σ))
    (selfAdj_smul _ (pick_sa hu σ))
  have he (F) : quad A F = t * quad (pick p σ) F + (1-t) * quad (pick u σ) F := by
    rw [show A = _ from rfl, quad_add, quad_smul, quad_smul]
  have hpos : psd (A - pick m σ) :=
    (psd_sub_iff hA (pick_sa hm σ)).2 fun F => (hl.mean σ F).trans_eq (he F).symm
  have hz : A - pick m σ = 0 := by
    refine B.psd_eq_zero hpos ?_ ?_
    · rw [quad_sub, he, sub_eq_zero]
      exact hh.symm
    · simp only [quad_sub, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sub_eq_zero]
      have hq : 0 < (q d : ℝ) := Nat.cast_pos.mpr (q_pos hd)
      unfold shearRead at hs
      field_simp at hs
      exact hs.symm
  intro F
  rw [← sub_eq_zero.mp hz, he]

/-- Arithmetic equality for stiffness and compliance at the same
positive split forces the two materials to coincide. -/
theorem inverse_pair_mean_rigid (hp : inverses p.1 p.2) (hu : inverses u.1 u.2)
    (hm : inverses m.1 m.2) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ∀ σ F, quad (pick m σ) F =
        t * quad (pick p σ) F + (1-t) * quad (pick u σ) F) : p.1 = u.1 := by
  apply ContinuousLinearMap.ext
  intro F
  let G := m.1 F
  have h := (hm.fenchel_eq F G).mpr rfl
  have h₁ : quad m.1 F = t * quad p.1 F + (1-t) * quad u.1 F := he .plus F
  have h₂ : quad m.2 G = t * quad p.2 G + (1-t) * quad u.2 G := he .minus G
  have ha := hp.fenchel F G
  have hb := hu.fenchel F G
  have z₁ : p.1 F = G := by
    apply (hp.fenchel_eq F G).mp
    apply le_antisymm _ ha
    apply le_of_mul_le_mul_left _ ht.1
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2.le)]
  have z₂ : u.1 F = G := by
    apply (hu.fenchel_eq F G).mp
    apply le_antisymm _ hb
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
    linarith [mul_le_mul_of_nonneg_left ha ht.1.le]
  exact z₁.trans z₂.symm

def readingsLE (B : Loads d) (p q : Pair d) : Prop :=
  ∀ σ, bulkRead σ p ≤ bulkRead σ q ∧ shearRead B σ p ≤ shearRead B σ q

private def score (B : Loads d) (p : Pair d) :=
  bulkRead .plus p + bulkRead .minus p + shearRead B .plus p + shearRead B .minus p

private theorem score_eq (B : Loads d) (hle : readingsLE B m p) (h : score B p ≤ score B m)
    (σ : Sign) : bulkRead σ m = bulkRead σ p ∧ shearRead B σ m = shearRead B σ p := by
  unfold score at h
  obtain ⟨ha,hb⟩ := hle .plus
  obtain ⟨hc,hd⟩ := hle .minus
  cases σ <;> constructor <;> linarith

private theorem continuous_score (B : Loads d) : Continuous (score B) :=
  (((continuous_bulkRead _).add (continuous_bulkRead _)).add
    (continuous_shearRead B _)).add (continuous_shearRead B _)

theorem closed_readingsLE (B : Loads d) (p : Pair d) :
    IsClosed {u | readingsLE B u p} := by
  apply closed_forall
  intro σ
  exact (isClosed_le (continuous_bulkRead σ) continuous_const).inter
    (isClosed_le (continuous_shearRead B σ) continuous_const)

variable {S : Set (Pair d)}

theorem mixable.mix (hm : mixable S) (hd : 0 < d) (hp : p ∈ S) (hu : u ∈ S)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ S, ∃ k, layerOK p u m k t := by
  let k : Frequency d := fun _ => 1
  have hk : k ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0,hd⟩ : (1:ℤ) = 0)
  obtain ⟨m,hm',hl⟩ := hm p hp u hu k hk t ht
  exact ⟨m,hm',k,hl⟩

theorem isotropize (hd : d = 2 ∨ d = 3) (B : Loads d)
    (hc : IsCompact S) (hi : ∀ u ∈ S, inverses u.1 u.2)
    (hr : rotationStable S) (hm : mixable S) (hp : p ∈ S) :
    ∃ u ∈ S, (∃ K M, isotropic u.1 K M) ∧ readingsLE B u p := by
  obtain ⟨u,⟨hu,hup⟩,hmin⟩ :=
    (hc.inter_right (closed_readingsLE B p)).exists_isMinOn
      ⟨p,hp,fun _ => ⟨le_rfl,le_rfl⟩⟩ (continuous_score B).continuousOn
  refine ⟨u,hu,isotropic_of_rotation (by omega) (hi u hu).1.1 ?_,hup⟩
  intro R hR
  have hv := hr u hu R hR
  have ht : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  obtain ⟨m,hmem,k,hl⟩ := hm.mix (by omega) hu hv ht
  have hle : readingsLE B m u := by
    intro σ
    have hb := hl.bulk σ
    have hs := hl.shear B σ
    rw [bulkRead_turn] at hb
    rw [shearRead_turn] at hs
    constructor <;> linarith
  have hle' : readingsLE B m p := fun σ =>
    ⟨(hle σ).1.trans (hup σ).1, (hle σ).2.trans (hup σ).2⟩
  have ht' : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  symm
  apply inverse_pair_mean_rigid (hi u hu) (hi _ hv) (hi m hmem) ht'
  intro σ
  obtain ⟨he₁,he₂⟩ := score_eq B hle (hmin ⟨hmem,hle'⟩) σ
  apply exact_mean_of_equal_readings hd B (hi u hu) (hi _ hv) (hi m hmem) hl σ
  · rw [bulkRead_turn]; linarith
  · rw [shearRead_turn]; linarith

/-- The same hydrostatic eigenpair survives removal of anisotropy. -/
theorem isotropicOfHydro (hd : d = 2 ∨ d = 3) {A : Family d}
    (hc : IsCompact (pairs A)) (hi : ∀ u ∈ pairs A, inverses u.1 u.2)
    (hr : rotationStable (pairs A)) (hm : mixable (pairs A))
    (hp : p ∈ pairs A) {K : ℝ} (he : p.1 (hydro d) = (d * K) • hydro d) :
    ∃ M, admitted A K M := by
  have hd' : 0 < d := by omega
  obtain ⟨B⟩ := loads_nonempty hd
  obtain ⟨u,hu,⟨K',M',hiso⟩,hread⟩ := isotropize hd B hc hi hr hm hp
  have hh (σ) : power σ (d * K') ≤ power σ (d * K) := by
    rw [← isotropic_bulkRead hd' (hi u hu) hiso σ,
      ← signed_eigen (hi p hp) he (hydro_unit hd') σ]
    exact (hread σ).1
  have hk := eigen_pos (hi p hp).1 he (hydro_unit hd')
  have hk' := (isotropic_positive hd (hi u hu).1 hiso).1
  have heq : (d:ℝ) * K' = d * K :=
    le_antisymm (hh .plus) ((inv_le_inv₀ hk' hk).mp (hh .minus))
  have hkk : K' = K := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd'.ne') heq
  rw [hkk] at hiso
  exact ⟨M',u,hu,hiso⟩

end Milton.Bounds
