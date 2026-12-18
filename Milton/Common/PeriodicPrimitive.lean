import Milton.Common.PartialDeriv
import Milton.Common.TranslateAverage
import Milton.Common.Periodic.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A translation-invariant periodic primitive

Average the fundamental theorem of calculus on segments from x to x+a,
with a ranging over one period. The resulting right inverse of divergence
on mean-zero functions is bounded in L² and commutes with derivatives.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ} {L : Lattice d} {f g : X d → ℝ}

section Measure

theorem ae_prod_mem_of_mem {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {s : Set A} {t : Set B}
    (hs : ∀ᵐ x ∂μ, x ∈ s) (ht : ∀ᵐ y ∂ν, y ∈ t) :
    ∀ᵐ p ∂μ.prod ν, p ∈ s ×ˢ t := by
  rw [ae_iff] at hs ht ⊢
  change μ sᶜ = 0 at hs
  change ν tᶜ = 0 at ht
  refine measure_mono_null (t := sᶜ ×ˢ univ ∪ univ ×ˢ tᶜ) ?_ ?_
  · rintro ⟨x,y⟩ h
    by_cases hx : x ∈ s
    · exact Or.inr ⟨mem_univ _, fun hy => h ⟨hx,hy⟩⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  · apply measure_union_null <;> simp [Measure.prod_prod, hs, ht]

theorem integrable_of_compact_carrier {A E : Type} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} [IsFiniteMeasure μ] {K : Set A} (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) {u : A → E} (hu : Continuous u) : Integrable u μ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hu.continuousOn
  exact (integrable_const C).mono' hu.aestronglyMeasurable (hm.mono fun x hx => hC x hx)

theorem probability_period (L : Lattice d) : IsProbabilityMeasure (periodMeasure L) where
  measure_univ := by
    unfold periodMeasure
    rw [Measure.map_apply L.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp

attribute [local instance] probability_period

def periodBox (L : Lattice d) := L '' Icc (0 : X d) (fun _ => (1 : ℝ))

theorem periodBox_compact (L : Lattice d) : IsCompact (periodBox L) :=
  isCompact_Icc.image L.continuous

def rayMeasure (L : Lattice d) : Measure (X d × ℝ) :=
  (periodMeasure L).prod (volume.restrict (Ioc (0 : ℝ) 1))

local instance rayIntervalProbability :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Ioc]

instance rayProbability (L : Lattice d) : IsProbabilityMeasure (rayMeasure L) := by
  unfold rayMeasure
  infer_instance

def rayBox (L : Lattice d) : Set (X d × ℝ) := periodBox L ×ˢ Icc (0 : ℝ) 1

theorem rayBox_compact (L : Lattice d) : IsCompact (rayBox L) :=
  (periodBox_compact L).prod isCompact_Icc

theorem ae_rayBox (L : Lattice d) : ∀ᵐ p ∂rayMeasure L, p ∈ rayBox L :=
  ae_prod_mem_of_mem (ae_period_cell L)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht)

theorem integrable_ray {E : Type} [NormedAddCommGroup E] {u : X d × ℝ → E}
    (L : Lattice d) (hu : Continuous u) : Integrable u (rayMeasure L) :=
  integrable_of_compact_carrier (rayBox_compact L) (ae_rayBox L) hu

end Measure

attribute [local instance] probability_period

def rayShift (p : X d × ℝ) : X d := p.2 • p.1

def rayWeight (i : Fin d) (p : X d × ℝ) : ℝ := -p.1 i

theorem continuous_rayShift : Continuous (rayShift (d := d)) :=
  continuous_snd.smul continuous_fst

theorem continuous_rayWeight (i : Fin d) : Continuous (rayWeight i) :=
  ((continuous_apply i).comp continuous_fst).neg

/-- Component of the periodic primitive. -/
def rayJ (L : Lattice d) (i : Fin d) (f : X d → ℝ) : X d → ℝ :=
  translateAvg (rayMeasure L) rayShift (rayWeight i) f

theorem rayJ_apply (L : Lattice d) (i : Fin d) (f : X d → ℝ) (x : X d) :
    rayJ L i f x = ∫ p, rayWeight i p * f (x + rayShift p) ∂rayMeasure L := rfl

theorem rayJ_integrable (L : Lattice d) (i : Fin d) (hf : Continuous f) (x : X d) :
    Integrable (fun p => rayWeight i p * f (x + rayShift p)) (rayMeasure L) :=
  integrable_ray L ((continuous_rayWeight i).mul
    (hf.comp (continuous_const.add continuous_rayShift)))

theorem rayJ_periodic (hp : periodic L f) (i : Fin d) : periodic L (rayJ L i f) := by
  intro n x
  rw [rayJ_apply, rayJ_apply]
  apply integral_congr_ae
  filter_upwards with p
  rw [add_right_comm x, hp n]

theorem rayJ_contDiff (L : Lattice d) (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (rayJ L i f) :=
  contDiff_translateAvg continuous_rayShift.measurable
    (integrable_ray L (continuous_rayWeight i))
    ((rayBox_compact L).image continuous_rayShift)
    ((ae_rayBox L).mono fun _ hp => mem_image_of_mem _ hp) hf

theorem rayJ_partialX (L : Lattice d) (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    partialX i (rayJ L j f) = rayJ L j (partialX i f) := by
  funext x
  exact fderiv_translateAvg_apply continuous_rayShift.measurable
    (integrable_ray L (continuous_rayWeight j))
    ((rayBox_compact L).image continuous_rayShift)
    ((ae_rayBox L).mono fun _ hp => mem_image_of_mem _ hp) (hf.of_le (by simp)) x _

theorem rayJ_sub (L : Lattice d) (hf : Continuous f) (hg : Continuous g) (i : Fin d) :
    rayJ L i (fun x => f x - g x) = fun x => rayJ L i f x - rayJ L i g x := by
  funext x
  simp only [rayJ_apply, mul_sub]
  rw [integral_sub (rayJ_integrable L i hf x) (rayJ_integrable L i hg x)]

theorem rayJ_sum {ι : Type} (L : Lattice d) (t : Finset ι) {u : ι → X d → ℝ}
    (hu : ∀ j ∈ t, Continuous (u j)) (i : Fin d) (x : X d) :
    rayJ L i (fun z => ∑ j ∈ t, u j z) x = ∑ j ∈ t, rayJ L i (u j) x := by
  simp only [rayJ_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j hj => rayJ_integrable L i (hu j hj) x)]

theorem rayJ_zero (L : Lattice d) (i : Fin d) : rayJ L i (fun _ => 0) = 0 := by
  funext x
  simp [rayJ_apply]

/-- The segment average is a right inverse for divergence on mean-zero fields. -/
theorem rayJ_div (hf : ContDiff ℝ ∞ f) (hp : periodic L f) (x : X d) :
    (∑ i, partialX i (rayJ L i f) x) =
      f x - ∫ z, f z ∂periodMeasure L := by
  let g (p : X d × ℝ) := fderiv ℝ f (x + rayShift p) p.1
  have hg : Continuous g :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.add continuous_rayShift)).clm_apply continuous_fst
  have hi := integrable_ray L hg
  have hseg (a : X d) :
      (∫ t in Ioc (0 : ℝ) 1, g (a,t)) = f (x + a) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • a)) (g (a,t)) t := by
      have ha : HasDerivAt (fun s : ℝ => x + s • a) a t := by
        simpa using (((hasDerivAt_id' t).smul_const a).const_add x)
      exact ((hf.differentiable (by simp) (x + t • a)).hasFDerivAt).comp_hasDerivAt t ha
    have hc : Continuous (fun t => g (a,t)) := hg.comp (continuous_const.prodMk continuous_id)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have hsum : (∑ i, partialX i (rayJ L i f) x) = -∫ p, g p ∂rayMeasure L := by
    simp only [rayJ_partialX L hf, rayJ_apply]
    rw [← integral_finsetSum _ (fun i _ =>
      rayJ_integrable L i (partialX_contDiff hf i).continuous x), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with p
    simp only [g, fderiv_eq_sum_partialX, rayWeight, neg_mul, Finset.sum_neg_distrib]
  rw [hsum]
  change Integrable g ((periodMeasure L).prod (volume.restrict (Ioc (0 : ℝ) 1))) at hi
  let : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  unfold rayMeasure
  rw [integral_prod _ hi]
  simp only [hseg]
  have hc : Continuous (fun a => f (x+a)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  have he : (∫ a, f (x+a) ∂periodMeasure L) = ∫ a, f a ∂periodMeasure L := by
    simp_rw [add_comm x]
    exact integral_add_periodic_univ hp x
  rw [integral_sub (integrable_period_continuous L hc) (integrable_const _), he]
  simp

theorem rayJ_mean_zero (hf : Continuous f) (hp : periodic L f)
    (hm : (∫ x, f x ∂periodMeasure L) = 0) (i : Fin d) :
    (∫ x, rayJ L i f x ∂periodMeasure L) = 0 := by
  let F (x : X d) (p : X d × ℝ) := rayWeight i p * f (x + rayShift p)
  have hi : Integrable (Function.uncurry F) ((periodMeasure L).prod (rayMeasure L)) := by
    apply integrable_of_compact_carrier ((periodBox_compact L).prod (rayBox_compact L))
      (ae_prod_mem_of_mem (ae_period_cell L) (ae_rayBox L))
    exact ((continuous_rayWeight i).comp continuous_snd).mul
      (hf.comp (continuous_fst.add (continuous_rayShift.comp continuous_snd)))
  change (∫ x, ∫ p, F x p ∂rayMeasure L ∂periodMeasure L) = 0
  rw [integral_integral_swap hi]
  simp only [F, integral_const_mul, integral_add_periodic_univ hp, hm, mul_zero, integral_zero]

theorem rayJ_comm (L : Lattice d) (hf : Continuous f) (i j : Fin d) :
    rayJ L i (rayJ L j f) = rayJ L j (rayJ L i f) := by
  funext x
  let F (p q : X d × ℝ) := rayWeight i p * (rayWeight j q * f (x + rayShift p + rayShift q))
  have hi : Integrable (Function.uncurry F) ((rayMeasure L).prod (rayMeasure L)) := by
    apply integrable_of_compact_carrier ((rayBox_compact L).prod (rayBox_compact L))
      (ae_prod_mem_of_mem (ae_rayBox L) (ae_rayBox L))
    exact ((continuous_rayWeight i).comp continuous_fst).mul
      (((continuous_rayWeight j).comp continuous_snd).mul
        (hf.comp ((continuous_const.add (continuous_rayShift.comp continuous_fst)).add
          (continuous_rayShift.comp continuous_snd))))
  simp only [rayJ_apply, ← integral_const_mul]
  change (∫ p, ∫ q, F p q ∂rayMeasure L ∂rayMeasure L) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [F]
  rw [add_right_comm x, mul_left_comm]

/-- Jensen's inequality for the square, proved by the supporting line. -/
theorem sq_integral_le_sq_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {g : A → ℝ} (hg : Integrable g μ)
    (hgg : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x^2 ∂μ := by
  let m := ∫ x, g x ∂μ
  have h := integral_mono ((hg.const_mul (2*m)).sub (integrable_const (m^2))) hgg
    (show (fun x => 2*m*g x - m^2) ≤ (fun x => g x^2)
      from fun x => by dsimp; nlinarith [sq_nonneg (g x - m)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul (2*m)) (integrable_const (m^2)), integral_const_mul] at h
  simpa only [m, integral_const, probReal_univ, one_smul,
    show ∀ a : ℝ, 2*a*a-a^2 = a^2 from fun a => by ring] using h

def rayCost (L : Lattice d) (i : Fin d) :=
  ∫ p, rayWeight i p ^ 2 ∂rayMeasure L

theorem rayCost_nonneg (L : Lattice d) (i : Fin d) : 0 ≤ rayCost L i :=
  integral_nonneg fun _ => sq_nonneg _

theorem rayJ_l2 (hf : ContDiff ℝ ∞ f) (hp : periodic L f) (i : Fin d) :
    (∫ x, rayJ L i f x ^ 2 ∂periodMeasure L) ≤
      rayCost L i * (∫ x, f x ^ 2 ∂periodMeasure L) := by
  let F (x : X d) (p : X d × ℝ) := rayWeight i p * f (x + rayShift p)
  let G (x : X d) (p : X d × ℝ) := F x p ^ 2
  have hi : Integrable (Function.uncurry G) ((periodMeasure L).prod (rayMeasure L)) := by
    apply integrable_of_compact_carrier ((periodBox_compact L).prod (rayBox_compact L))
      (ae_prod_mem_of_mem (ae_period_cell L) (ae_rayBox L))
    exact (((continuous_rayWeight i).comp continuous_snd).mul
      (hf.continuous.comp (continuous_fst.add (continuous_rayShift.comp continuous_snd)))).pow 2
  have hg (x : X d) : Integrable (G x) (rayMeasure L) := by
    apply integrable_ray
    exact ((continuous_rayWeight i).mul
      (hf.continuous.comp (continuous_const.add continuous_rayShift))).pow 2
  have hp2 : periodic L (fun x => f x ^ 2) := fun n x => congrArg (· ^ 2) (hp n x)
  calc
    _ ≤ ∫ x, ∫ p, G x p ∂rayMeasure L ∂periodMeasure L :=
      integral_mono (integrable_period_continuous L ((rayJ_contDiff L hf i).continuous.pow 2))
        hi.integral_prod_left (fun x =>
          sq_integral_le_sq_integral (rayJ_integrable L i hf.continuous x) (hg x))
    _ = _ := by
      rw [integral_integral_swap hi]
      have hx (p : X d × ℝ) : (∫ x, G x p ∂periodMeasure L) =
          rayWeight i p^2 * ∫ x, f x^2 ∂periodMeasure L := by
        simp only [G, F, mul_pow, integral_const_mul]
        rw [integral_add_periodic_univ hp2]
      simp_rw [hx]
      exact integral_mul_const _ _

end Milton.Elastic
