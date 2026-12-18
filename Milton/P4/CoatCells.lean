import Milton.P4.Partition
import Milton.P4.Coating

/-!
# Exact-fraction coating of a partition

The small projection error is imposed before division by the global
minority fraction. Tangential columns are normalized by the local
retained fraction, so their extension vanishes off the conducting core.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix Partition
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius

variable {L ε ξ : ℝ} {C : T → ℝ} {p q : Partition} {S A B : Set T}

def test (p : Partition) (A : Set T) (ξ : ℝ) (i : Ix) : W :=
  axis i (mask A - mask p.region + (ξ:ℂ) • p.scalar trP)

/-- V is a normalized current, and Z approximates the projected jump. -/
structure Filling (L ξ ε : ℝ) (C : T → ℝ) (p : Partition)
    (A : Set T) [Fact (MeasurableSet A)] (V Z : Ix → W) : Prop where
  part : A ⊆ p.region
  mass : volume.real A = volume.real p.region - ξ * p.total trP
  cost : (∫ x in p.region \ A, C x) ≤ ξ*L*(∫ x in p.region, C x) + ε
  support : ∀ i, V i ∈ phase A
  current : ∀ i, ‖G.starProjection (V i - p.field Label.U i)‖ ≤ ε
  shift : ∀ i, ‖V i - (phase A).starProjection (p.field Label.U i)‖^2 ≤
    4*ξ^2*L^4 * volume.real p.region
  lost : ∀ i, ‖rest (phase A) (p.field Label.U i)‖^2 ≤ ξ*L^3 * volume.real p.region
  inside : ∀ i, Z i ∈ phase p.region
  proj : ∀ i, ‖G.starProjection (test p A ξ i) - Z i‖ ≤ ε
  onCore : ∀ i, (phase A).starProjection (Z i) =
    ξ • (phase A).starProjection (p.field Label.P i)

theorem col_bound (hs : MeasurableSet S) {U : Mat} (hu : ‖U‖ ≤ L) (i : Ix) :
    ‖col S U i‖^2 ≤ L^2 * volume.real S := by
  refine (component_sq (col S U) i).trans ?_
  rw [col_energy hs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) measureReal_nonneg

private theorem bound_inv {f : ℝ} (hf : 1/2 ≤ f) :
    0 ≤ f⁻¹ ∧ f⁻¹ ≤ 2 := by
  have hp : 0 < f := by linarith
  rw [inv_le_iff_one_le_mul₀ hp]
  exact ⟨by positivity, by linarith⟩

private theorem bound_shift {f v : ℝ} (hf : 1/2 ≤ f) (he : 1-f = ξ*v)
    (hξ : 0 < ξ) (hv : |v| ≤ L) :
    (f⁻¹ - 1)^2 ≤ (2 * ξ * L)^2 := by
  have hv' := (bound_inv hf).2
  have h : f⁻¹ - 1 = f⁻¹ * (1-f) := by rw [mul_sub, mul_one, inv_mul_cancel₀ (by linarith)]
  rw [h, he, ← sq_abs, abs_mul, abs_mul, abs_of_pos hξ,
    abs_of_nonneg (bound_inv hf).1, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_right hv' hξ.le) hv (abs_nonneg _) (by positivity)) 2

private theorem norm_current {f : ℝ} (hf : 1/2 ≤ f)
    (U : Mat) (i : Ix)
    (he : ‖G.starProjection (vecField (fun j => (U j i:ℂ))
      (mask A - (f:ℂ) • mask S))‖ < ε/2) :
    ‖G.starProjection (f⁻¹ • col A U i - col S U i)‖ ≤ ε := by
  have h : f⁻¹ • col A U i - col S U i =
      f⁻¹ • vecField (fun j => (U j i:ℂ)) (mask A - (f:ℂ) • mask S) := by
    have h₁ : vecField (fun j => (U j i:ℂ)) (mask A - (f:ℂ) • mask S) =
        col A U i - f • col S U i := by
      rw [← ofReal_smul]
      apply PiLp.ext
      intro j
      change (U j i:ℂ) • (mask A - (f:ℂ) • mask S) =
        (U j i:ℂ) • mask A - (f:ℂ) • (U j i:ℂ) • mask S
      rw [smul_sub, smul_comm (f:ℂ)]
    rw [h₁, smul_sub, inv_smul_smul₀ (by linarith : f ≠ 0)]
  rw [h, proj_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (bound_inv hf).1]
  exact (mul_le_mul (bound_inv hf).2 he.le (norm_nonneg _) (by norm_num)).trans (by linarith)

private theorem one_test (S A : Set T) (l : Label) (ξ : ℝ) (i : Ix) :
    test (.tile S l) A ξ i =
      axis i (mask A - ((1-ξ*l.P.trace : ℝ):ℂ) • mask S) := by
  rw [test, region, Partition.scalar, trP, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, sub_smul, one_smul, smul_smul]
  abel_nf

private theorem one_core [Fact (MeasurableSet A)] (hs : MeasurableSet S) (ha : A ⊆ S)
    {P : Mat} {Z : W} {i : Ix}
    (he : ∀ j, ∀ᵐ x : T, x ∈ A → Z j x = ((ξ * P j i:ℝ):ℂ)) :
    (phase A).starProjection Z = ξ • (phase A).starProjection (col S P i) := by
  rw [col_clip hs ha, ← col_smul]
  apply PiLp.ext
  intro j
  apply Lp.ext
  filter_upwards [phase_apply A Z j, he j,
    block_apply (show MeasurableSet A from Fact.out) (fun k => ((ξ • P) k i:ℂ)) j]
    with x h₁ h₂ h₃
  rw [h₁, col, h₃, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x ∈ A <;> simp [h, h₂]

private theorem one_shift [Fact (MeasurableSet A)] {f : ℝ} {l : Label}
    (hs : MeasurableSet S) (ha : A ⊆ S) (hl : Label.Valid L l)
    (hf : 1/2 ≤ f) (he : 1-f = ξ*l.P.trace) (hξ : 0 < ξ) (i : Ix) :
    ‖f⁻¹ • col A l.U i - (phase A).starProjection (col S l.U i)‖^2 ≤
      4*ξ^2*L^4 * volume.real S := by
  rw [col_clip hs ha, show f⁻¹ • col A l.U i - col A l.U i = (f⁻¹-1) • col A l.U i by
    rw [sub_smul,one_smul], sq_smul]
  have hu : ‖col A l.U i‖^2 ≤ L^2 * volume.real S :=
    (col_bound Fact.out hl.sizeU i).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono ha) (sq_nonneg L))
  refine (mul_le_mul (bound_shift hf he hξ hl.traceP) hu (sq_nonneg _) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

private theorem one_lost [hma : Fact (MeasurableSet A)] {l : Label}
    (hs : MeasurableSet S) (ha : A ⊆ S) (hl : Label.Valid L l)
    (hm : volume.real A = (1-ξ*l.P.trace)*volume.real S) (hξ : 0 < ξ) (i : Ix) :
    ‖rest (phase A) (col S l.U i)‖^2 ≤ ξ*L^3 * volume.real S := by
  have he : col S l.U i - col A l.U i = col (S \ A) l.U i := by
    rw [sub_eq_iff_eq_add, ← col_union (hs.diff hma.out) hma.out disjoint_sdiff_left,
      sdiff_union_of_subset ha]
  rw [rest, col_clip hs ha, he]
  refine (col_bound (hs.diff hma.out) hl.sizeU i).trans ?_
  have hμ := measureReal_union (μ := volume) disjoint_sdiff_left hma.out (s₁ := S \ A)
  rw [sdiff_union_of_subset ha, hm] at hμ
  have hm' : volume.real (S \ A) = ξ*l.P.trace * volume.real S := by linarith only [hμ]
  rw [hm']
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp hl.traceP).2
    (show 0 ≤ ξ*L^2*volume.real S from by positivity)
  linarith only [h']

theorem fill_tile {l : Label}
    (hs : MeasurableSet S) (hl : Label.Valid L l) (hξ : 0 < ξ) (hξ' : ξ*L ≤ 1/2)
    (hc : Integrable C volume) (hc' : ∀ x, 0 ≤ C x) (he : 0 < ε) :
    ∃ A : Set T, ∃ _ : Fact (MeasurableSet A), ∃ V Z : Ix → W,
      Filling L ξ ε C (.tile S l) A V Z := by
  let f := 1 - ξ*l.P.trace
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hl.traceP).2 hξ.le
  have hf : 1/2 ≤ f := by unfold f; linarith
  obtain ⟨A,ha,hm,hv,hd,hr⟩ := coating hs l.P l.U hl.pos hl.orth ξ hξ
    (by change 0 < f; linarith) C hc (ε/2) (half_pos he)
  let _ : Fact (MeasurableSet A) := ⟨hm⟩
  choose Z hz hz' hz'' using fun i => (hr i).2
  refine ⟨A, inferInstance, fun i => f⁻¹ • col A l.U i, Z, ha, ?_, ?_,
    fun i => (phase A).smul_of_tower_mem _ (col_mem hm _ i),
    fun i => norm_current hf l.U i (hr i).1, ?_, ?_, hz', ?_, ?_⟩
  · rw [region, total, trP, hv]; ring
  · rw [region]
    have hi : 0 ≤ ∫ x in S, C x := setIntegral_nonneg hs (fun x _ => hc' x)
    linarith only [hd, he, mul_le_mul_of_nonneg_right hp hi]
  · exact one_shift hs ha hl hf (by unfold f; ring) hξ
  · exact one_lost hs ha hl hv hξ
  · intro i
    rw [one_test]
    exact (hz i).le.trans (half_le_self he.le)
  · exact fun i => one_core hs ha (hz'' i)

private theorem diff_union (hd : Disjoint p.region q.region) (ha : A ⊆ p.region) (hb : B ⊆ q.region) :
    (p.region ∪ q.region) \ (A ∪ B) = p.region \ A ∪ q.region \ B := by
  ext x
  have h₁ := fun h : x ∈ p.region => disjoint_left.mp hd h
  have h₂ := fun h : x ∈ A => ha h
  have h₃ := fun h : x ∈ B => hb h
  simp only [mem_sdiff, mem_union]
  tauto

private theorem test_add [ma : Fact (MeasurableSet A)] [mb : Fact (MeasurableSet B)]
    (hp : Clean L p) (hq : Clean L q) (hd : Disjoint p.region q.region)
    (hd' : Disjoint A B) (ξ : ℝ) (i : Ix) :
    test (.join p q) (A ∪ B) ξ i = test p A ξ i + test q B ξ i := by
  rw [test, test, test, region, Partition.scalar, ← map_add]
  congr 1
  simp only [mask, indicator2_union ma.out mb.out hd', indicator2_union hp.meas hq.meas hd,
    smul_add]
  abel

private theorem sum_error {u v w z : W} (hu : ‖u-w‖ ≤ ε/2) (hv : ‖v-z‖ ≤ ε/2) :
    ‖u+v-(w+z)‖ ≤ ε := by
  rw [show u+v-(w+z) = (u-w)+(v-z) by abel]
  exact (norm_add_le _ _).trans (by linarith only [hu,hv])

private theorem diff_norm {u v w z : W} {c : ℝ}
    (_hp : Clean L p) (hq : Clean L q) (hd : Disjoint p.region q.region)
    (hu : u ∈ phase p.region) (hv : v ∈ phase q.region)
    (hw : w ∈ phase p.region) (hz : z ∈ phase q.region)
    (he : ‖u-w‖^2 ≤ c * volume.real p.region)
    (hf : ‖v-z‖^2 ≤ c * volume.real q.region) :
    ‖u+v-(w+z)‖^2 ≤ c * volume.real (p.region ∪ q.region) := by
  rw [show u+v-(w+z) = (u-w)+(v-z) by abel,
    split_norm hd ((phase _).sub_mem hu hw) ((phase _).sub_mem hv hz),
    measureReal_union hd hq.meas, mul_add]
  exact add_le_add he hf

private theorem fill_join [ma : Fact (MeasurableSet A)] [mb : Fact (MeasurableSet B)]
    [Fact (MeasurableSet (A ∪ B))] {V Z V' Z' : Ix → W}
    (hp : Clean L p) (hq : Clean L q) (hd : Disjoint p.region q.region)
    (ha : Filling L ξ (ε/2) C p A V Z) (hb : Filling L ξ (ε/2) C q B V' Z')
    (hc : Integrable C volume) :
    Filling L ξ ε C (.join p q) (A ∪ B) (V+V') (Z+Z') := by
  have hd' := hd.mono ha.part hb.part
  have hU (i : Ix) := hp.field_mem Label.U i
  have hU' (i : Ix) := hq.field_mem Label.U i
  have hcl (i : Ix) := split_proj hd ha.part hb.part (hU i) (hU' i)
  have hm (i : Ix) := inside_mono ha.part
    ((phase A).starProjection_apply_mem (p.field Label.U i))
  have hn (i : Ix) := inside_mono hb.part
    ((phase B).starProjection_apply_mem (q.field Label.U i))
  refine ⟨union_subset_union ha.part hb.part, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [region, total, measureReal_union hd' mb.out, measureReal_union hd hq.meas,
      ha.mass, hb.mass]
    ring
  · rw [region, diff_union hd ha.part hb.part, setIntegral_union
      (hd.mono sdiff_subset sdiff_subset) (hq.meas.diff mb.out) hc.integrableOn hc.integrableOn,
      setIntegral_union hd hq.meas hc.integrableOn hc.integrableOn]
    linarith only [ha.cost,hb.cost]
  · intro i
    exact (phase _).add_mem (inside_mono subset_union_left (ha.support i))
      (inside_mono subset_union_right (hb.support i))
  · intro i
    rw [Pi.add_apply, field, sub_add_eq_sub_sub, add_sub_right_comm,
      show V i - p.field Label.U i + V' i - q.field Label.U i =
        V i - p.field Label.U i + (V' i - q.field Label.U i) by abel, map_add]
    exact (norm_add_le _ _).trans (by linarith only [ha.current i,hb.current i])
  · intro i
    rw [Pi.add_apply, field, hcl, region]
    exact diff_norm hp hq hd (inside_mono ha.part (ha.support i))
      (inside_mono hb.part (hb.support i)) (hm i) (hn i) (ha.shift i) (hb.shift i)
  · intro i
    rw [rest, field, hcl, region]
    exact diff_norm hp hq hd (hU i) (hU' i) (hm i) (hn i) (ha.lost i) (hb.lost i)
  · intro i
    exact (phase _).add_mem (inside_mono subset_union_left (ha.inside i))
      (inside_mono subset_union_right (hb.inside i))
  · intro i
    rw [test_add hp hq hd hd', map_add, Pi.add_apply]
    exact sum_error (ha.proj i) (hb.proj i)
  · intro i
    rw [Pi.add_apply, field, split_proj hd ha.part hb.part (ha.inside i) (hb.inside i),
      split_proj hd ha.part hb.part (hp.field_mem _ i) (hq.field_mem _ i),
      ha.onCore, hb.onCore, smul_add]

theorem fill (hp : Clean L p) (hξ : 0 < ξ) (hξ' : ξ*L ≤ 1/2)
    (hc : Integrable C volume) (hc' : ∀ x, 0 ≤ C x) (he : 0 < ε) :
    ∃ A : Set T, ∃ _ : Fact (MeasurableSet A), ∃ V Z : Ix → W, Filling L ξ ε C p A V Z := by
  induction hp generalizing ε with
  | tile hs hl => exact fill_tile hs hl hξ hξ' hc hc' he
  | join hp hq hd ih ik =>
    obtain ⟨A,ma,V,Z,ha⟩ := ih (half_pos he)
    obtain ⟨B,mb,V',Z',hb⟩ := ik (half_pos he)
    let _ : Fact (MeasurableSet (A ∪ B)) := ⟨ma.out.union mb.out⟩
    exact ⟨A ∪ B, inferInstance, _, _, fill_join hp hq hd ha hb hc⟩

end Milton.P4.Spatial
