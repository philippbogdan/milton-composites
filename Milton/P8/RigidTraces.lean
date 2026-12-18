import Milton.P8.RigidContactBalls
import Milton.P8.TranslationBound
import Milton.P8.LipschitzGradient

/-!
A contact value is a value of the affine motion on a convex body.
No representative of an arbitrary Sobolev function is evaluated at an
isolated point. A mismatch is tested on an open set of volume K τ² and
compared to translations of a residual with arbitrarily small energy.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic Set MeasureTheory Filter Topology Metric
open scoped Pointwise ENNReal

variable {d : ℕ} {c : Cell d} {s t : Set (X d)} {p q : X d} {f g w : X d → ℝ}

theorem nearby_period (c : Cell d) (p : X d) :
    ∃ (a : X d) (R C : ℝ), 0 < R ∧ 0 ≤ C ∧ ∀ S ⊆ ball p R,
      volume.real S = C * c.avg.real ((fun x => x+a) ⁻¹' S) := by
  let L := c.lattice
  let u : X d := fun _ => 1/2
  let a := p - L u
  let e := place L a
  have hU := e.isOpenMap _ (isOpen_ball (x := u) (ε := (1/2:ℝ)))
  have hmem : p ∈ e '' ball u (1/2) :=
    ⟨u,mem_ball_self (by norm_num),by rw [show e u = L u + (p-L u) from rfl,add_sub_cancel]⟩
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hU p hmem
  let C := (ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|).toReal
  refine ⟨a,R,C,hR,ENNReal.toReal_nonneg,?_⟩
  intro S hs
  let B := (fun x => x+a) ⁻¹' S
  have hi : L ⁻¹' B ⊆ Icc (0 : X d) (fun _ => 1) := by
    intro x hx
    have he : e x ∈ S := hx
    have ha : x ∈ ball u (1/2) := by
      have h := hsub (hs he)
      obtain ⟨y,hy,hy'⟩ := h
      exact (e.injective hy') ▸ hy
    have he' (i : Fin d) : |x i - 1/2| < 1/2 := by
      rw [mem_ball,dist_eq_norm] at ha
      exact (Real.norm_eq_abs _).symm.le.trans_lt ((norm_le_pi_norm (x-u) i).trans_lt ha)
    exact ⟨fun i => by change 0 ≤ x i; linarith [(abs_lt.mp (he' i)).1],
      fun i => by change x i ≤ 1; linarith [(abs_lt.mp (he' i)).2]⟩
  have hm : c.avg B = volume (L ⁻¹' B) := by
    have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
    change periodMeasure L B = _
    rw [periodMeasure,hL.map_apply,Measure.restrict_apply' measurableSet_Icc,
      inter_eq_self_of_subset_left hi]
  have hv : volume S = volume (L '' (L ⁻¹' B)) := by
    rw [image_preimage_eq B L.surjective]
    exact (measure_preimage_add_right volume a S).symm
  rw [measureReal_def,hv,Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul,← hm]
  rfl

/-- Arbitrarily small translation constants modulo one continuous function. -/
def SmallIncrements (c : Cell d) (w : X d → ℝ) : Prop :=
  ∀ a : X d, ∀ η : ℝ, 0 < η →
    ∃ v : X d → ℝ, Continuous v ∧ periodic c.lattice v ∧
      ∀ τ : ℝ, let D := fun x => ((w-v) (x+τ • a) - (w-v) x)^2
        Integrable D c.avg ∧ (∫ x, D x ∂c.avg) ≤ η*τ^2

section
attribute [local instance] instMeasureSpaceUnitAddCircle torusHaar

theorem shifted_integrable (hp : periodic c.lattice f) (h : Integrable f c.avg)
    (q : X d) : Integrable (fun x => f (x+q)) c.avg := by
  let L := c.lattice
  change periodic L f at hp
  have e := representative_measurableEmbedding L
  change Integrable f (periodMeasure L) at h
  change Integrable (fun x => f (x+q)) (periodMeasure L)
  rw [← (representative_measurePreserving L).map_eq,e.integrable_map_iff,
    ← memLp_one_iff_integrable] at h ⊢
  have he (t : UnitAddTorus (Fin d)) :
      f (representative L t + q) = f (representative L (t + reducePeriod L q)) :=
    hp.eq_of_reducePeriod_eq (by simp only [reducePeriod_add, reducePeriod_representative])
  simpa only [Function.comp_def,he] using!
    h.comp_measurePreserving (measurePreserving_add_right volume (reducePeriod L q))
end

theorem period_lower (hp : periodic c.lattice f) (hi : Integrable f c.avg)
    (hn : ∀ x, 0 ≤ f x) {k : ℝ} (hs : MeasurableSet s)
    (he : ∀ᵐ x ∂volume, x ∈ s → k ≤ f x) (a : X d) :
    c.avg.real ((fun x => x+a) ⁻¹' s) * k ≤ ∫ x, f x ∂c.avg := by
  let T := (fun x => x+a) ⁻¹' s
  have hm : MeasurableSet T := hs.preimage (measurable_id.add measurable_const)
  have hper : (∫ x, f (x+a) ∂c.avg) = ∫ x, f x ∂c.avg := integral_add_periodic_univ hp a
  change c.avg.real T * k ≤ _
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hm,← hper]
  apply integral_mono_ae ((integrable_const k).indicator hm) (shifted_integrable hp hi a)
  have hae := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae he
  filter_upwards [(average_ac c.lattice).ae_le hae] with x hx
  by_cases ht : x ∈ T
  · rw [indicator_of_mem ht]; exact hx ht
  · rw [indicator_of_notMem ht]; exact hn _

theorem short_step (q : X d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (τ : ℝ), 2 ≤ n ∧ 0 < τ ∧ τ ≤ 1/2 ∧ (n:ℝ)*τ = 1 ∧ τ*‖q‖ < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (‖q‖ / δ))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hn' : (2:ℕ) ≤ n := by
    have : (1:ℕ) < n := by exact_mod_cast h₁
    omega
  have hp : 0 < (n:ℝ) := by linarith
  refine ⟨n,(n:ℝ)⁻¹,hn',inv_pos.mpr hp,?_,mul_inv_cancel₀ hp.ne',?_⟩
  · have hle : (2:ℝ) ≤ n := by exact_mod_cast hn'
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hle
  · rw [inv_mul_lt_iff₀ hp]
    exact (div_lt_iff₀ hδ).mp h₂

theorem mismatch_radius (hf : Continuous f) (hg : Continuous g) (hne : f p ≠ g p)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ r ≤ R ∧
      ∀ x ∈ ball p r, ∀ y ∈ ball p r, 2*ε < |g y - f x| := by
  let ε := |g p-f p| / 4
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (by norm_num)
  obtain ⟨r₁,hr₁,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := p)) ε hp
  obtain ⟨r₂,hr₂,hg'⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := p)) ε hp
  refine ⟨ε,min R (min r₁ r₂),hp,lt_min hR (lt_min hr₁ hr₂),min_le_left _ _,?_⟩
  intro x hx y hy
  have ha := hf' ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hb := hg' ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq,abs_lt] at ha hb
  have he : 4*ε = |g p-f p| := by unfold ε; ring
  rcases le_total 0 (g p-f p) with h | h
  · rw [abs_of_nonneg h] at he
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos h] at he
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem increment_square {x y a b ε : ℝ} (hε : 0 < ε)
    (hg : 2*ε < |y-x|) (hv : |b-a| < ε) : ε^2 ≤ ((y-b)-(x-a))^2 := by
  rw [abs_lt] at hv
  have h : ε ≤ |(y-b)-(x-a)| := by
    rcases lt_abs.mp hg with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le h 2

theorem contact_value (hd : dimOK d) (hs : Body s) (ht : Body t)
    (hp : p ∈ s ∩ t) (he : d = 2 ∨ ∃ q ∈ s ∩ t, q ≠ p)
    (hw : SmallIncrements c w) (hper : periodic c.lattice w)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ᵐ x ∂volume, x ∈ interior s → w x = f x)
    (h₂ : ∀ᵐ x ∂volume, x ∈ interior t → w x = g x) :
    f p = g p := by
  by_contra hne
  obtain ⟨a,R,C,hR,hC,hV⟩ := nearby_period c p
  obtain ⟨ε,r,hε,hr,hrR,hmis⟩ := mismatch_radius hf hg hne hR
  obtain ⟨q,K,hK,hpoc⟩ := contact_pockets hd hs ht hp he hr
  let η := (K * ε^2)/(C+1)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : C*η < K*ε^2 := by
    have heq : η * (C+1) = K*ε^2 := div_mul_cancel₀ _ (by positivity)
    linarith only [heq,hη]
  obtain ⟨v,hv,hvp,hb⟩ := hw q η hη
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall p r).uniformContinuousOn_of_continuous hv.continuousOn) ε hε
  obtain ⟨n,τ,hn,hτ,hh,hn',hdist⟩ := short_step q hδ
  obtain ⟨S,hS,hvol,hpair⟩ := hpoc n hn τ hτ hh hn'
  let D := fun x => ((w-v) (x+τ • q) - (w-v) x)^2
  have hpD : periodic c.lattice D := by
    intro m x
    simp only [D,Pi.sub_apply,add_right_comm x (c.lattice _) (τ • q),hper m,hvp m]
  have h₃ : ∀ᵐ x ∂volume, x ∈ S → ε^2 ≤ D x := by
    filter_upwards [h₁,(measurePreserving_add_right volume (τ • q)).quasiMeasurePreserving.ae h₂]
      with x hx hy hxS
    obtain ⟨⟨hx',hxs⟩,⟨hy',hys⟩⟩ := hpair x hxS
    have hv' : |v (x+τ • q) - v x| < ε := by
      rw [← Real.dist_eq]
      refine huc _ (ball_subset_closedBall hys) _ (ball_subset_closedBall hxs) ?_
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
      exact hdist
    simp only [D,Pi.sub_apply,hx hx',hy hy']
    exact increment_square hε (hmis _ hxs _ hys) hv'
  have hi : Integrable D c.avg := (hb τ).1
  have hle : (∫ x, D x ∂c.avg) ≤ η*τ^2 := (hb τ).2
  have hc := period_lower hpD hi (fun _ => sq_nonneg _) hS.measurableSet h₃ a
  have hsub : S ⊆ ball p R :=
    fun x hx => ball_subset_ball hrR (hpair x hx).1.2
  have hlt : (K*ε^2)*τ^2 < (K*ε^2)*τ^2 := calc
    _ = volume.real S * ε^2 := by rw [hvol]; ring
    _ = C * (c.avg.real ((fun x => x+a) ⁻¹' S) * ε^2) := by rw [hV S hsub,mul_assoc]
    _ ≤ C * (η*τ^2) := mul_le_mul_of_nonneg_left (hc.trans hle) hC
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hsmall (by positivity)
  exact (lt_irrefl _ hlt)

def trivialBasis (d : ℕ) : Lattice d := ContinuousLinearEquiv.refl ℝ (X d)

def total (H : V d) (u : X d → X d) (x : X d) : X d := stretch H x + u x

def Longitudinal (F : Set (X d)) (u : X d → X d) : Prop :=
  ∃ A : Set (X d), (∀ᵐ x ∂volume, x ∈ A) ∧
    ∀ x ∈ A, ∀ y ∈ A, segment ℝ x y ⊆ interior F →
      dotProduct (x-y) (u x-u y) = 0

theorem Longitudinal.rigid {F : Set (X d)} {u : X d → X d} (h : Longitudinal F u)
    (hs : Body s) (hf : s ⊆ F) : ∃ m, Matches (trivialBasis d) u s m := by
  obtain ⟨A,hA,he⟩ := h
  have hd : interior s ⊆ closure (A ∩ interior s) := by
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro U hu hxu
    by_contra hn
    have hz : volume (U ∩ interior s) = 0 := by
      rw [ae_iff] at hA
      refine measure_mono_null ?_ hA
      exact fun y hy h => hn ⟨y,hy.1,h,hy.2⟩
    exact (hu.inter isOpen_interior).measure_pos volume ⟨x,hxu,hx⟩ |>.ne' <| hz
  have hi := hs.thick.mono (isOpen_interior.subset_interior_iff.mpr hd)
  obtain ⟨m,hm⟩ := motion_of_chords (u := u) hi (by
    intro x hx y hy
    exact he x hx.1 y hy.1 ((hs.convex.interior.segment_subset hx.2 hy.2).trans (interior_mono hf)))
  refine ⟨m,?_⟩
  filter_upwards [hA] with x hx hx' using hm ⟨hx,hx'⟩

theorem coherent_of_increments (hd : dimOK d) {F : Set (X d)} {u : X d → X d} {H : V d}
    (h : Longitudinal F (total H u)) (hp : periodic c.lattice u)
    (hw : ∀ i, SmallIncrements c (fun x => u x i)) :
    Coherent (trivialBasis d) F (total H u) := by
  refine ⟨fun _ hs hf => h.rigid hs hf,?_⟩
  intro s t hs ht _ _ m n hm hn x hx he
  have hm' (m : Motion d) : Continuous (fun y => m y - stretch H y) :=
    m.continuous.sub (stretchMap H).continuous
  change m x = n x
  ext i
  suffices hsub : m x i - stretch H x i = n x i - stretch H x i by linarith only [hsub]
  change (m x - stretch H x) i = (n x - stretch H x) i
  apply contact_value hd hs ht hx he (hw i) (fun k y => congrFun (hp k y) i)
    ((continuous_apply i).comp (hm' m)) ((continuous_apply i).comp (hm' n))
  · filter_upwards [hm] with y hy hy'
    have hy'' : stretch H y + u y = m y := hy hy'
    exact congrFun (show u y = m y - stretch H y by rw [← hy'',add_sub_cancel_left]) i
  · filter_upwards [hn] with y hy hy'
    have hy'' : stretch H y + u y = n y := hy hy'
    exact congrFun (show u y = n y - stretch H y by rw [← hy'',add_sub_cancel_left]) i

end Milton.P8.Rigid
