import Milton.P5.TreeMoments
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.Hull

/-!
Lift each law to a common fraction and moment data. The coordinates of
the latter lie in a compact product. The closed and convex constraints
on the pair remain closed and convex on projection to the law. This
avoids any assumption that different tests use different trees.
-/

noncomputable section
namespace Milton.P5
open Filter Set
open scoped Topology

/-- One set of moments simultaneously accounts for the whole response. -/
def Carries (L : Law) (D : Moments) : Prop :=
  Regular D ∧ Obstruct D ∧ Fits D L

def admissible : Set Law := {L | ∃ D, Carries L D}

def bound : Moments := (1, fun a => ‖a‖, fun a b => ‖a‖ * ‖b‖)

theorem in_box {D : Moments} (h : Regular D) : D ∈ Icc (-bound) bound := by
  exact ⟨⟨show -1 ≤ frac D from by linarith only [h.frac_low],
    (fun a => (abs_le.mp (h.mu_bound a)).1),
    fun a b => (abs_le.mp (h.pair_bound a b)).1⟩,
    h.frac_high, (fun a => (abs_le.mp (h.mu_bound a)).2),
    fun a b => (abs_le.mp (h.pair_bound a b)).2⟩

theorem persistent {ι : Type*} {F : Filter ι} [F.NeBot] {d : ι → Moments}
    {l : ι → Law} {D : Moments} {L : Law}
    (hd : Tendsto d F (𝓝 D)) (hl : Tendsto l F (𝓝 L))
    (h : ∀ᶠ i in F, Carries (l i) (d i)) : Carries L D := by
  have hf : Tendsto (fun i => frac (d i)) F (𝓝 (frac D)) := hd.fst_nhds
  have hm (a) : Tendsto (fun i => μ (d i) a) F (𝓝 (μ D a)) :=
    tendsto_pi_nhds.mp hd.snd_nhds.fst_nhds a
  have hk (a b) : Tendsto (fun i => K (d i) a b) F (𝓝 (K D a b)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd.snd_nhds.snd_nhds a) b
  refine ⟨?_, ?_, ?_⟩
  · exact {
      frac_low := ge_of_tendsto hf (h.mono fun _ x => x.1.frac_low)
      frac_high := le_of_tendsto hf (h.mono fun _ x => x.1.frac_high)
      mass := le_of_tendsto (hm _) (h.mono fun _ x => x.1.mass)
      mono := fun a b he => le_of_tendsto_of_tendsto (hm a) (hm b)
        (h.mono fun _ x => x.1.mono _ _ he)
      add := fun a b => tendsto_nhds_unique_of_eventuallyEq (hm _) ((hm a).add (hm b))
        (h.mono fun _ x => x.1.add _ _)
      smul := fun c a => tendsto_nhds_unique_of_eventuallyEq (hm _) ((hm a).const_mul c)
        (h.mono fun _ x => x.1.smul _ _)
      symm := fun a b => tendsto_nhds_unique_of_eventuallyEq (hk a b) (hk b a)
        (h.mono fun _ x => x.1.symm _ _)
      pair_add := fun a b c => tendsto_nhds_unique_of_eventuallyEq (hk _ _) ((hk a c).add (hk b c))
        (h.mono fun _ x => x.1.pair_add _ _ _)
      pair_smul := fun c a b => tendsto_nhds_unique_of_eventuallyEq (hk _ _) ((hk a b).const_mul c)
        (h.mono fun _ x => x.1.pair_smul _ _ _)
      pos := fun a => ge_of_tendsto (hk a a) (h.mono fun _ x => x.1.pos _)
      dom := fun a => le_of_tendsto_of_tendsto (hk a a) (hm _) (h.mono fun _ x => x.1.dom _)
    }
  · intro p r he
    have ht : Tendsto (fun i => residual (d i) p r) F (𝓝 (residual D p r)) :=
      ((((hf.const_mul 27).const_add 9).add ((hm p).const_mul 175)).add
        ((hm r).const_mul 5175)).add ((hk p r).const_mul 7500)
    exact ge_of_tendsto ht (h.mono fun _ x => x.2.1 p r he)
  · intro s t v e hs hs' ht ht' hv he
    have hr := tendsto_pi_nhds.mp hl (reading hs hs' ht v e)
    have hc := ((((hr.sub_const (shear s e)).sub (hf.const_mul t)).add
      ((hm (signal s v)).const_mul (t^2))).sub
      ((hk (signal s v) (signal s v)).const_mul (t^3))).abs
    exact le_of_tendsto hc (h.mono fun _ x => x.2.2 hs hs' ht ht' hv he)

theorem closed_admissible : IsClosed admissible := by
  let box := Icc (-bound) bound
  have : CompactSpace box := isCompact_iff_compactSpace.mp isCompact_Icc
  let lifted : Set (Law × box) := {x | Carries x.1 x.2.val}
  have hl : IsClosed lifted := by
    apply isClosed_iff_forall_filter.mpr
    intro x F hF hs hx
    have ht : Tendsto id F (𝓝 x) := tendsto_id'.mpr hx
    have hd : Tendsto (fun y : Law × box => y.2.val) F (𝓝 x.2.val) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto x).mono_left hx
    exact persistent hd ht.fst_nhds (le_principal_iff.mp hs)
  have eq : admissible = Prod.fst '' lifted := by
    ext L
    constructor
    · rintro ⟨D,hD⟩
      exact ⟨⟨L,D,in_box hD.1⟩,hD,rfl⟩
    · rintro ⟨⟨L',D⟩,hD,rfl⟩
      exact ⟨D.val,hD⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hl

private theorem mix_regular {D E : Moments} (hd : Regular D) (he : Regular E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Regular (a • D + b • E) := by
  have hm (p) : μ (a • D + b • E) p = a*μ D p + b*μ E p := rfl
  have hk (p r) : K (a • D + b • E) p r = a*K D p r + b*K E p r := rfl
  have hf : frac (a • D + b • E) = a*frac D + b*frac E := rfl
  constructor
  · rw [hf]
    exact add_nonneg (mul_nonneg ha hd.frac_low) (mul_nonneg hb he.frac_low)
  · rw [hf]
    linarith only [hab, mul_le_mul_of_nonneg_left hd.frac_high ha,
      mul_le_mul_of_nonneg_left he.frac_high hb]
  · rw [hm]
    linarith only [hab, mul_le_mul_of_nonneg_left hd.mass ha, mul_le_mul_of_nonneg_left he.mass hb]
  · intro p r h
    rw [hm,hm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd.mono _ _ h) ha)
      (mul_le_mul_of_nonneg_left (he.mono _ _ h) hb)
  · intro p r
    simp only [hm, hd.add, he.add]
    ring
  · intro c p
    simp only [hm, hd.smul, he.smul]
    ring
  · intro p r
    rw [hk,hk,hd.symm,he.symm]
  · intro p q r
    simp only [hk, hd.pair_add, he.pair_add]
    ring
  · intro c p r
    simp only [hk, hd.pair_smul, he.pair_smul]
    ring
  · intro p
    rw [hk]
    exact add_nonneg (mul_nonneg ha (hd.pos _)) (mul_nonneg hb (he.pos _))
  · intro p
    rw [hm,hk]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd.dom _) ha)
      (mul_le_mul_of_nonneg_left (he.dom _) hb)

theorem mix_carries {L M : Law} {D E : Moments} (hD : Carries L D) (hE : Carries M E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Carries (a • L + b • M) (a • D + b • E) := by
  obtain ⟨hd,od,fd⟩ := hD
  obtain ⟨he,oe,fe⟩ := hE
  refine ⟨mix_regular hd he ha hb hab, ?_, ?_⟩
  · intro p r h
    have hmix : residual (a • D + b • E) p r = a * residual D p r + b * residual E p r := by
      unfold residual
      rw [show frac (a • D + b • E) = a*frac D + b*frac E from rfl,
        show μ (a • D + b • E) p = a*μ D p + b*μ E p from rfl,
        show μ (a • D + b • E) r = a*μ D r + b*μ E r from rfl,
        show K (a • D + b • E) p r = a*K D p r + b*K E p r from rfl]
      linarith only [hab]
    rw [hmix]
    linarith only [hab, mul_le_mul_of_nonneg_left (od p r h) ha,
      mul_le_mul_of_nonneg_left (oe p r h) hb]
  · intro s t v e hs hs' ht ht' hv he'
    have h₁ := abs_le.mp (fd hs hs' ht ht' hv he')
    have h₂ := abs_le.mp (fe hs hs' ht ht' hv he')
    let p := signal s v
    rw [abs_le]
    change -(128*t^4) ≤ a*L _ + b*M _ - shear s e - t*(a*frac D+b*frac E) +
        t^2*(a*μ D p+b*μ E p) - t^3*(a*K D p p+b*K E p p) ∧
      a*L _ + b*M _ - shear s e - t*(a*frac D+b*frac E) +
        t^2*(a*μ D p+b*μ E p) - t^3*(a*K D p p+b*K E p p) ≤ 128*t^4
    unfold p
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁.1 ha, mul_le_mul_of_nonneg_left h₂.1 hb,
        congrArg (fun x => x * (shear s e + -(128*t^4))) hab]
    · linarith only [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 hb,
        congrArg (fun x => x * (shear s e + 128*t^4)) hab]

theorem convex_admissible : Convex ℝ admissible := by
  rintro L ⟨D,hd⟩ M ⟨E,he⟩ a b ha hb hab
  exact ⟨_,mix_carries hd he ha hb hab⟩

def treeLaws : Set Law := treeLaw '' {t | t.Valid}

theorem closed_hull_subset : closure (convexHull ℝ treeLaws) ⊆ admissible := by
  apply closure_minimal _ closed_admissible
  apply convexHull_min _ convex_admissible
  rintro L ⟨t,ht,rfl⟩
  exact ⟨treeData t, tree_regular ht, tree_obstruct ht, tree_fits ht⟩

end Milton.P5
