import Milton.P8.RigidGrid
import Milton.P8.Normalize

/-!
Scaled grid volume in lattice coordinates. Inside a single open
fundamental cube the union over all integer translates of a box
has measure at most the volume of the original box. This avoids
counting which translates cross which faces of the cube.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private def intVec (z : Fin d → ℤ) : X d := fun i => (z i : ℝ)

private theorem translated_box_le (B : Set (X d)) (hB : MeasurableSet B) :
    volume (⋃ z : Fin d → ℤ, ((fun x => x + -intVec z) ⁻¹' B ∩ openCube d)) ≤
      volume B := by
  let U (z : Fin d → ℤ) := B ∩ ((fun x => x + intVec z) ⁻¹' openCube d)
  have hm (z) : MeasurableSet (U z) :=
    hB.inter ((isOpen_openCube d).measurableSet.preimage (measurable_id.add_const _))
  have hdisj : Pairwise (fun z w => Disjoint (U z) (U w)) := by
    intro z w hne
    rw [disjoint_left]
    intro x hz hw
    apply hne
    ext i
    obtain ⟨hz₁,hz₂⟩ := mem_openCube.mp (show x + intVec z ∈ openCube d from hz.2) i
    obtain ⟨hw₁,hw₂⟩ := mem_openCube.mp (show x + intVec w ∈ openCube d from hw.2) i
    simp only [Pi.add_apply,intVec] at hz₁ hz₂ hw₁ hw₂
    have h₁ : (z i : ℝ) < (w i:ℝ) + 1 := by linarith
    have h₂ : (w i : ℝ) < (z i:ℝ) + 1 := by linarith
    have a : z i < w i + 1 := by exact_mod_cast h₁
    have b : w i < z i + 1 := by exact_mod_cast h₂
    omega
  have he (z : Fin d → ℤ) :
      volume ((fun x => x + -intVec z) ⁻¹' B ∩ openCube d) = volume (U z) := by
    have hs : (fun x => x + -intVec z) ⁻¹' B ∩ openCube d =
        (fun x => x + -intVec z) ⁻¹' U z := by
      ext x
      simp only [U, mem_inter_iff, mem_preimage, neg_add_cancel_right]
    rw [hs, (measurePreserving_add_right volume _).measure_preimage (hm z).nullMeasurableSet]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [he]
  rw [← measure_iUnion hdisj hm]
  exact measure_mono (iUnion_subset fun z => inter_subset_left)

private theorem scaled_ball_le (L : Lattice d) {N : ℕ} (hN : 0 < (N : ℝ)) (a : X d) :
    (periodMeasure L).real (scaleLattice L (inv_pos.mpr hN) ''
      (⋃ z : Fin d → ℤ, Metric.ball (a + periodVec N z) 4)) ≤ (8 / (N:ℝ))^d := by
  let B : Set (X d) := Icc (fun i => (a i - 4) / N) (fun i => (a i + 4) / N)
  have hB : MeasurableSet B := measurableSet_Icc
  have hvol : volume B = ENNReal.ofReal ((8 / (N:ℝ))^d) := by
    have he (i) : (a i + 4) / N - (a i - 4) / N = 8 / (N:ℝ) := by ring
    simp [B, Real.volume_Icc_pi, he, ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 8 / N)]
  let U := scaleLattice L (inv_pos.mpr hN) ''
    (⋃ z : Fin d → ℤ, Metric.ball (a + periodVec N z) 4)
  have hU : IsOpen U := (scaleLattice L (inv_pos.mpr hN)).isOpenMap _
    (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hsub : L ⁻¹' U ∩ openCube d ⊆
      ⋃ z : Fin d → ℤ, ((fun x => x + -intVec z) ⁻¹' B ∩ openCube d) := by
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨z,?_,hx⟩
    rw [scaleLattice_apply,← map_smul] at he
    have hxy := L.injective he
    have hyx : y = (N:ℝ) • x := by rw [← hxy, smul_inv_smul₀ hN.ne']
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h (i) := (norm_le_pi_norm (y-(a + periodVec N z)) i).trans_lt hz
    rw [hyx] at h
    change x + -intVec z ∈ B
    simp only [periodVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_lt] at h
    constructor
    · intro i
      change (a i - 4) / (N:ℝ) ≤ x i + -(z i:ℝ)
      rw [div_le_iff₀ hN]
      linarith [(h i).1]
    · intro i
      change x i + -(z i:ℝ) ≤ (a i + 4) / (N:ℝ)
      rw [le_div_iff₀ hN]
      linarith [(h i).2]
  have hle : periodMeasure L U ≤ ENNReal.ofReal ((8 / (N:ℝ))^d) := by
    rw [periodMeasure_openCube, Measure.map_apply L.continuous.measurable hU.measurableSet,
      Measure.restrict_apply (hU.measurableSet.preimage L.continuous.measurable), ← hvol]
    exact (measure_mono hsub).trans (translated_box_le B hB)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem small_hubs {d : ℕ} [NeZero d] (hd : dimOK d) (L : Lattice d)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (hN : 0 < (N : ℝ)), 4*k+4 ≤ N ∧
      (periodMeasure L).real (scaleLattice L (inv_pos.mpr hN) ''
        (⋃ (h : Fin k) (i : Dir d) (j : Fin N) (z : Fin d → ℤ),
          Metric.ball (start N h i j.val z) 4)) < δ := by
  let C : ℝ := k * ((d:ℝ)+1) * 64
  obtain ⟨N,h⟩ := exists_nat_gt (max ((4*k+4 : ℕ) : ℝ) (max 8 (C/δ)))
  have hN₈ := (le_max_left (8:ℝ) (C/δ)).trans_lt ((le_max_right _ _).trans_lt h)
  have hN : 0 < (N:ℝ) := by linarith
  have hN' : ((4*k+4 : ℕ) : ℝ) ≤ N := (le_max_left _ _).trans h.le
  have hc := (le_max_right (8:ℝ) (C/δ)).trans_lt ((le_max_right _ _).trans_lt h)
  refine ⟨N,hN,by exact_mod_cast hN',?_⟩
  let : IsFiniteMeasure (periodMeasure L) := by
    constructor
    rw [periodMeasure_openCube, Measure.map_apply L.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_openCube]
    exact ENNReal.one_lt_top
  let U (h : Fin k) (i : Dir d) (j : Fin N) :=
    scaleLattice L (inv_pos.mpr hN) ''
      (⋃ z : Fin d → ℤ, Metric.ball (start N h i j.val z) 4)
  have hub_le (h : Fin k) (i : Dir d) (j : Fin N) :
      (periodMeasure L).real (U h i j) ≤ (8 / (N:ℝ))^2 := by
    refine (scaled_ball_le L hN (hub d h + (j.val:ℝ) • step i)).trans ?_
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hN).mpr hN₈.le)
      (by unfold dimOK at hd; omega)
  have hunion : scaleLattice L (inv_pos.mpr hN) ''
        (⋃ (h : Fin k) (i : Dir d) (j : Fin N) (z : Fin d → ℤ),
          Metric.ball (start N h i j.val z) 4) =
      ⋃ (h : Fin k) (i : Dir d) (j : Fin N), U h i j := by
    simp only [U, image_iUnion]
  rw [hunion]
  calc
    _ ≤ ∑ _h : Fin k, ∑ _i : Dir d, ∑ _j : Fin N, (8 / (N:ℝ))^2 := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun h _ => ?_)
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => hub_le h i j)
    _ = C / N := by
      simp only [C, Finset.sum_const, Finset.card_univ, Dir, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ < δ := (div_lt_iff₀ hN).mpr (by linarith [(div_lt_iff₀ hδ).mp hc])

end Milton.P8.Rigid
