import Milton.P11.Concrete
import Milton.P8.Theorem81
import Milton.P9.Estimates

/-!
The single-cell and supremum statements of paper C, Theorems 3 to 5, with voids.
They rest on the formal construction with a finite interface, which is not the
construction with fibres that the paper prints.
The second namespace is Theorem 5, for the incompressible sheet.
-/

noncomputable section
namespace Milton.ElasticChecks

open MeasureTheory Set Milton.Elastic Milton.Porous Milton.Bounds Milton.Companion.P14
open scoped InnerProductSpace

/-- The strict void rectangle, including the zero coordinates, on one cell. -/
theorem strict_void {d : ℕ} (hd : d = 2 ∨ d = 3) {κ μ f K M : ℝ}
    (hk : 0 < κ) (hm : 0 < μ) {C : Tensor d} (hi : isotropic C κ μ)
    (hf : 0 < f) (hf' : f < 1)
    (hK : K ∈ Ico 0 (f*κ*bulkShift d μ / (bulkShift d μ + (1-f)*κ)))
    (hM : M ∈ Ico 0 (f*μ*shearShift d κ μ / (shearShift d κ μ + (1-f)*μ))) :
    ∃ c : Cell d, c.frac = f ∧ P8.finiteInterface c ∧ pair c C K M := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : (d:ℝ)*K ∈ Ico 0 (maxHydro d κ μ f .void) := by
    refine ⟨mul_nonneg hd₀.le hK.1,?_⟩
    rw [maxHydro]
    simpa only [mul_assoc,mul_div_assoc] using mul_lt_mul_of_pos_left hK.2 hd₀
  have hy : 2*M ∈ Ico 0 (maxShear d κ μ f .void) := by
    refine ⟨mul_nonneg (by norm_num) hM.1,?_⟩
    rw [maxShear]
    simpa only [mul_assoc,mul_div_assoc] using mul_lt_mul_of_pos_left hM.2 (by norm_num : (0:ℝ)<2)
  have h := P14.strict_rectangle hd .void hk hm hi hf hf' hx hy
  have hs := ((P8.theorem81 d hd C (hi.pd hk hm) .void).2 f hf hf').2.2.2.2.2
  obtain ⟨c,hc,hr,hfin⟩ := hs _ h
  refine ⟨c,hc,hfin rfl,_,hr,?_⟩
  rw [IsotropicPhase.law, mul_div_cancel_left₀ _ hd₀.ne', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact iso_isotropic ..

private def cutoff (x y a : ℝ) := x*(a+y)/(y*(a+x))

private theorem cutoff_range {x y a : ℝ} (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < a) :
    cutoff x y a ∈ Ico 0 1 := by
  have hy := hx.trans_lt hxy
  unfold cutoff
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hxy ha]

private theorem below {x y a f : ℝ} (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < a)
    (hf : cutoff x y a < f) (hf' : f < 1) :
    x ∈ Ico 0 (f*y*a/(a+(1-f)*y)) := by
  have hy := hx.trans_lt hxy
  have hn := sub_pos.mpr hf'
  unfold cutoff at hf
  rw [div_lt_iff₀ (by positivity)] at hf
  refine ⟨hx,?_⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hf]

/-- C, Theorem 4(b). The cell can also have a finite interface and M can be zero. -/
theorem prescribed_pair {d : ℕ} (hd : d = 2 ∨ d = 3) {κ μ K M : ℝ}
    (hk : 0 < κ) (hm : 0 < μ) {C : Tensor d} (hi : isotropic C κ μ)
    (hK : K ∈ Ico 0 κ) (hM : M ∈ Ico 0 μ) :
    ∃ c : Cell d, 0 < c.frac ∧ c.frac < 1 ∧ P8.finiteInterface c ∧ pair c C K M := by
  have hb := P14.bulkShift_pos (by omega : 2 ≤ d) hm
  have hs := P14.shearShift_pos d hk hm
  have h₁ := cutoff_range hK.1 hK.2 hb
  have h₂ := cutoff_range hM.1 hM.2 hs
  obtain ⟨f,hf,hf'⟩ := exists_between (max_lt h₁.2 h₂.2)
  have ha := lt_of_le_of_lt (le_max_left _ _) hf
  have hc := lt_of_le_of_lt (le_max_right _ _) hf
  have hp := h₁.1.trans_lt ha
  obtain ⟨c,he,hbdy,hp'⟩ := strict_void hd hk hm hi hp hf'
    (below hK.1 hK.2 hb ha hf') (below hM.1 hM.2 hs hc hf')
  exact ⟨c,he.symm ▸ hp,he.symm ▸ hf',hbdy,hp'⟩

/-- A general check on the incompressible model using an affine shear. -/
theorem shear_bound {μ K M : ℝ} {c : Cell 2} (h : incompressible c μ K M) :
    M ≤ c.frac * μ := by
  obtain ⟨T,hi,hg⟩ := h
  obtain ⟨F,hf,hn⟩ := exists_shear (by decide : 2 ≤ 2)
  have hq : quad T F ≤ ∫ _ in c.solid, 2 * μ * ⟪F, F⟫_ℝ ∂c.avg :=
    (hg F).1 ⟨_, P8.strain_const c F, Filter.Eventually.of_forall fun _ _ => hf, rfl⟩
  rw [hi.quad_shear hf, setIntegral_const, smul_eq_mul] at hq
  have hp := mul_pos (show (0:ℝ)<2 by norm_num) (real_inner_self_pos.mpr hn)
  apply le_of_mul_le_mul_right _ hp
  unfold Cell.frac
  linarith only [hq]

def sheetShears (μ : ℝ) : Set ℝ :=
  {M | ∃ c : Cell 2, c.frac < 1 ∧ incompressible c μ 0 M}

/-- One sheet, with a finite interface, for every positive shear below μ. -/
theorem prescribed_sheet {μ M : ℝ} (hm : 0 < μ) (hM : M ∈ Ioo 0 μ) :
    ∃ c : Cell 2, 0 < c.frac ∧ c.frac < 1 ∧ P8.finiteInterface c ∧
      incompressible c μ 0 M := by
  have hs := div_pos hM.1 hm
  have hs' : M/μ < 1 := (div_lt_one hm).mpr hM.2
  have hg : 2*(M/μ)/(1+M/μ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hs']
  obtain ⟨f,hf,hf'⟩ := exists_between hg
  have hp : 0 < f := lt_trans (by positivity) hf
  have hlim : M/μ < f/(2-f) := by
    rw [div_lt_iff₀ (by positivity)] at hf
    rw [lt_div_iff₀ (by linarith)]
    linarith only [hf]
  obtain ⟨c,he,hfin,hi⟩ := P11.Transfer.prescribe hp hf' hs hlim
  exact ⟨c,he.symm ▸ hp,he.symm ▸ hf',hfin,by simpa [mul_div_cancel₀ M hm.ne'] using hi μ hm⟩

/-- C, Theorem 5(c). The supremum over all fractions below one is not attained. -/
theorem sheet_supremum {μ : ℝ} (hm : 0 < μ) :
    IsLUB (sheetShears μ) μ ∧ μ ∉ sheetShears μ := by
  have hu : ∀ M ∈ sheetShears μ, M < μ := by
    rintro M ⟨c,hf,hc⟩
    exact (shear_bound hc).trans_lt (mul_lt_of_lt_one_left hm hf)
  refine ⟨⟨fun M h => (hu M h).le,?_⟩,fun h => (lt_irrefl μ) (hu μ h)⟩
  intro r hr
  by_contra! h
  obtain ⟨m,h₁,h₂⟩ := exists_between (max_lt hm h)
  obtain ⟨c,_,hf,_,hc⟩ := prescribed_sheet hm ⟨(le_max_left _ _).trans_lt h₁,h₂⟩
  exact (not_lt.mpr (hr (show m ∈ sheetShears μ from ⟨c,hf,hc⟩))) ((le_max_right _ _).trans_lt h₁)

open Filter
open scoped Topology

private theorem remove_factor {x y : ℝ} (h : ∀ δ : ℝ, 0 < δ → x / (1+δ)^2 ≤ y) :
    x ≤ y := by
  have ht : Tendsto (fun δ : ℝ => (1+δ)^2*y) (𝓝[>] 0) (𝓝 y) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun δ : ℝ => (1+δ)^2*y) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi (0:ℝ))
  refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono ?_)
  intro δ hδ
  have hd : 0 < δ := hδ
  exact (div_le_iff₀' (by positivity : 0 < (1+δ)^2)).mp (h δ hd)

private theorem soft_bounds {f μ B : ℝ} (hf : 0 < f) (hf' : f < 1)
    (hm : 0 < μ) (hb : 0 < B) :
    maxHydro 2 B μ f .void ≤ 2 * (f*μ/(1-f)) ∧
    maxShear 2 B μ f .void ≤ 2 * (f*μ/(2-f)) := by
  have hn := sub_pos.mpr hf'
  have hp : 0 < 2-f := by linarith
  have hs := P14.shearShift_pos 2 hb hm
  have ht : shearShift 2 B μ ≤ μ := by
    simp only [shearShift, ite_true]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg μ]
  constructor
  · rw [maxHydro, show bulkShift 2 μ = μ by norm_num [bulkShift], Nat.cast_ofNat,
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn]
    linarith only [mul_pos hf (sq_pos_of_pos hm)]
  · rw [maxShear, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hf.le hm.le) hn.le)
      (sub_nonneg.mpr ht)]

/-- A second check of the compressible penalty problem using exact zero
bulk. This also checks the strict inequality at the two pure fractions. -/
theorem penalty {d : ℕ} (hd : d = 2 ∨ d = 3) {κ μ p : ℝ}
    (hk : 0 < κ) (hm : 0 < μ) {C : Tensor d} (hi : isotropic C κ μ) (hp : 0 < p) :
    let costs := {r : ℝ | ∃ (c : Cell d) (K M : ℝ), pair c C K M ∧ r = M - p*K}
    IsLUB costs μ ∧ μ ∉ costs := by
  dsimp
  have hu : ∀ (c : Cell d) (K M : ℝ), pair c C K M → M - p*K < μ :=
    fun _ _ _ hc => P9.penalty_lt (by omega) hk hm (hi.pd hk hm) hi hc hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro r ⟨c,K,M,hc,rfl⟩
    exact (hu c K M hc).le
  · intro r hr
    by_contra! h
    obtain ⟨m,h₁,h₂⟩ := exists_between (max_lt hm h)
    obtain ⟨c,_,_,_,hc⟩ := prescribed_pair hd hk hm hi (K := 0) (M := m)
      ⟨le_rfl,hk⟩ ⟨(le_max_left _ _).trans h₁.le,h₂⟩
    have hmr : m ≤ r := hr ⟨c,0,m,hc,by ring⟩
    exact (not_lt.mpr hmr) ((le_max_right _ _).trans_lt h₁)
  · rintro ⟨c,K,M,hc,he⟩
    exact (hu c K M hc).ne he.symm

end Milton.ElasticChecks

/-!
Paper C, Theorem 5. The two bounds, the single cell below both bounds
and the isotropic part of the closure, with no restriction on the anisotropy
of approximating sheets. This argument also treats the two zero moduli.
It uses the complementary energy directly, without inverting the response.
-/

namespace Milton.SheetChecks

open Milton.Elastic Milton.P8 Milton.P11 Milton.P11.Transfer Milton.Porous
open Milton.Bounds Milton.Companion.P14 Set Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {c : Cell 2} {R T : Tensor 2} {μ K M f : ℝ}

/-- The strain for the companion problem at a desired mean stress H. -/
private def liftStrain (F H : V 2) : V 2 := (2:ℝ) • F + (1/2:ℝ) • Sheet.J H

private theorem lift_work (F H : V 2) :
    ⟪liftStrain F H,H⟫_ℝ = 2*⟪F,H⟫_ℝ + quad Sheet.J H/2 := by
  rw [liftStrain,inner_add_left,v_inner_smul_left,v_inner_smul_left,real_inner_comm H
    (Sheet.J H),quad]
  ring

private theorem lift_response (hK : 0 ≤ K) (hM : M < 1) (F : V 2) :
    iso 2 (K/(2+K)) (M/(2-M)) (liftStrain F (iso 2 K M F)) = iso 2 K M F := by
  have hk : (2+K) ≠ 0 := by linarith
  have hm : (2-M) ≠ 0 := by linarith
  rw [liftStrain, map_add, map_smul, map_smul, Sheet.J,
    iso_comp_apply (by decide), iso_comp_apply (by decide)]
  simp only [iso_apply,smul_add,smul_smul,add_add_add_comm]
  rw [← add_smul,← add_smul]
  norm_num only
  congr 2 <;> field_simp <;> ring

private theorem boundR (hf : c.frac < 1) (hr : response c .void reference R) (X : V 2) :
    quad R X ≤ 2*⟪X,X⟫_ℝ := by
  have he : quad reference X = 2*⟪X,X⟫_ℝ := by
    rw [reference,(iso_isotropic ..).2]
    norm_num
  refine (response_affine hr X).trans ?_
  rw [he]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) real_inner_self_nonneg) hf.le

/-- Compare the two complementary costs at arbitrary mean stress.
The shifted trial in dual_bound supplies the missing nonnegative square. -/
private theorem lower_charge (hf : c.frac < 1) (hr : response c .void reference R)
    {F H U : V 2} (he : R (liftStrain F U) = U) {y : Field 2} (hy : dual c .void H y) :
    4*⟪F,H⟫_ℝ - 2*⟪F,U⟫_ℝ ≤ ∫ x, charge (y x) ∂c.avg := by
  let G := liftStrain F U
  let X := H-U
  have hG : R G = U := he
  have h₀ := dual_bound pd_reference hr hy (G + (1/2:ℝ) • X)
  have hq : quad R G = 2*⟪F,U⟫_ℝ + quad Sheet.J U / 2 := by
    rw [quad,hG]
    exact lift_work F U
  rw [quad_add_vec hr.1,quad_smul_vec,hq,mixed_comm hr.1,hG,inner_add_left,
    v_inner_smul_left,v_inner_smul_left] at h₀
  have hb := boundR hf hr X
  have hj : quad Sheet.J X ≤ ⟪X,X⟫_ℝ := by
    rw [quad_cofactor]
    have h := trace_sq_le X
    norm_num only at h
    linarith
  have hX : ⟪X,X⟫_ℝ = ⟪X,H⟫_ℝ - ⟪X,U⟫_ℝ := by
    rw [← inner_sub_right]
  have hJ : quad Sheet.J X = quad Sheet.J H - 2*⟪H,Sheet.J U⟫_ℝ + quad Sheet.J U :=
    quad_sub_vec Sheet.J_self _ _
  have hw : ⟪G,H⟫_ℝ = 2*⟪F,H⟫_ℝ + ⟪H,Sheet.J U⟫_ℝ/2 := by
    rw [show G = (2:ℝ) • F + (1/2:ℝ) • Sheet.J U from rfl,inner_add_left,
      v_inner_smul_left,v_inner_smul_left,real_inner_comm H (Sheet.J U)]
    ring
  rw [charge_balance hy]
  linarith only [h₀,hb,hj,hX,hJ,hw]

private theorem direct_lower (hr : response c .void reference R) {F U : V 2}
    (he : R (liftStrain F U) = U) {z : Field 2} (hz : P11.Trial c F z) :
    ⟪F,U⟫_ℝ ≤ 2*P11.cost c z := by
  obtain ⟨y,hy,hq⟩ := dual_exists pd_reference hr (liftStrain F U)
  rw [he] at hy
  rw [quad,he,lift_work] at hq
  have hb := cost_lower hz (show stress c U y from hy.1) (1/2)
  rw [dual_work (p := .void) hz.1 hy,charge_balance hy,hq] at hb
  linarith

private theorem direct_upper (hf : c.frac < 1) (hr : response c .void reference R)
    {F U : V 2} (he : R (liftStrain F U) = U) {B : ℝ} (hb : 0 < B)
    {A : Tensor 2} (ha : response c .void (iso 2 B 1) A) :
    quad A F ≤ ⟪F,U⟫_ℝ := by
  obtain ⟨y,hy,hq⟩ := dual_exists (iso_pd _ hb one_pos) ha F
  have hl := lower_charge hf hr he hy
  have hu := (pressure_cost hb hy).trans_eq hq
  unfold quad at hu ⊢
  linarith

private theorem transfer (hf : 0 < c.frac) (hf' : c.frac < 1) (hm : 0 < μ)
    (hr : response c .void reference (iso 2 (K/(2+K)) (M/(2-M))))
    (hK : 0 ≤ K) (hM : M < 1) :
    incompressible c μ (μ*K) (μ*M) := by
  refine ⟨iso 2 (μ*K) (μ*M),iso_isotropic ..,fun F => ?_⟩
  have hscale : quad (iso 2 (μ*K) (μ*M)) F = μ * quad (iso 2 K M) F := by
    rw [(iso_isotropic ..).2,(iso_isotropic ..).2]
    ring
  rw [hscale]
  constructor
  · rintro _ ⟨z,hz,htz,rfl⟩
    have hl := mul_le_mul_of_nonneg_left
      (direct_lower hr (lift_response hK hM F) ⟨hz,htz⟩) hm.le
    rw [integral_const_mul]
    unfold P11.cost at hl
    unfold quad
    linarith
  · intro r hr'
    have hu : Hard.value c 1 F ≤ quad (iso 2 K M) F :=
      Hard.of_finite le_rfl hf hf' one_pos
        (fun _ hB _ hA => direct_upper hf' hr (lift_response hK hM F) hB hA)
    rw [← div_le_iff₀' hm]
    refine le_trans ((Hard.glb le_rfl hf hf' one_pos F).2 ?_) hu
    rintro _ ⟨z,hz,rfl⟩
    rw [div_le_iff₀' hm,Hard.cost,integral_const_mul]
    have hh := hr' (show _ ∈ _ from ⟨z,hz.1,hz.2,rfl⟩)
    rw [integral_const_mul] at hh
    linarith

/-- A single cell, with finite boundary measure, for every pair strictly
below the upper bounds. The requested two moduli can include either zero. -/
theorem single_sheet (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ)
    (hK : K ∈ Ico 0 (f*μ/(1-f))) (hM : M ∈ Ico 0 (f*μ/(2-f))) :
    ∃ c : Cell 2, c.frac = f ∧ finiteInterface c ∧ incompressible c μ K M := by
  let k := K/μ
  let m := M/μ
  have hk : 0 ≤ k := div_nonneg hK.1 hm.le
  have ht : 0 ≤ m := div_nonneg hM.1 hm.le
  have hn : 0 < 1-f := by linarith
  have hp : 0 < 2-f := by linarith
  have hk' : k*(1-f) < f := by
    rw [show k = K/μ from rfl,div_mul_eq_mul_div,div_lt_iff₀ hm]
    exact (lt_div_iff₀ hn).mp hK.2
  have ht' : m*(2-f) < f := by
    rw [show m = M/μ from rfl,div_mul_eq_mul_div,div_lt_iff₀ hm]
    exact (lt_div_iff₀ hp).mp hM.2
  have ht1 : m < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  have ha : 0 < 2+k := by linarith
  have hb : 0 < 2-m := by linarith
  have hx : k/(2+k) ∈ Ico 0
      (f*1*bulkShift 2 1 / (bulkShift 2 1 + (1-f)*1)) := by
    refine ⟨div_nonneg hk ha.le,?_⟩
    norm_num [bulkShift]
    rw [div_lt_div_iff₀ ha (by linarith)]
    linarith
  have hy : m/(2-m) ∈ Ico 0
      (f*1*shearShift 2 1 1 / (shearShift 2 1 1 + (1-f)*1)) := by
    refine ⟨div_nonneg ht hb.le,?_⟩
    norm_num [shearShift]
    rw [div_lt_div_iff₀ hb (by linarith)]
    linarith
  obtain ⟨c,hc,hfin,A,hr,hi⟩ :=
    ElasticChecks.strict_void (Or.inl rfl) one_pos one_pos (iso_isotropic 2 1 1) hf hf' hx hy
  rw [hi.eq_iso] at hr
  have hh := transfer (hc.symm ▸ hf) (hc.symm ▸ hf') hm hr hk ht1
  refine ⟨c,hc,hfin,?_⟩
  simpa only [k,m,mul_div_cancel₀ _ hm.ne'] using hh

/-- All hard responses, as functions with the topology of pointwise convergence. -/
def hardForms (f μ : ℝ) : Set (V 2 → ℝ) :=
  {q | ∃ c : Cell 2, c.frac = f ∧ q = Hard.value c μ}

/-- Domination by a soft response is closed when the allowable set of
dominating tensors is compact. There is one tensor for all loads. -/
private theorem domination_closed {S : Set (Tensor 2)} (hs : IsCompact S) (a : ℝ) :
    IsClosed {q : V 2 → ℝ | ∃ A ∈ S, ∀ F, q F ≤ a * quad A F} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let D := {p : (V 2 → ℝ) × S | ∀ F, p.1 F ≤ a*quad p.2.val F}
  have hD : IsClosed D := by
    unfold D
    rw [ofPred_forall]
    exact isClosed_iInter fun F => isClosed_le ((continuous_apply F).comp continuous_fst)
      (continuous_const.mul ((P8.continuous_quad F).comp (continuous_subtype_val.comp continuous_snd)))
  have he : {q : V 2 → ℝ | ∃ A ∈ S, ∀ F, q F ≤ a * quad A F} = Prod.fst '' D := by
    ext q
    constructor
    · rintro ⟨A,ha,hA⟩
      exact ⟨(q,⟨A,ha⟩),hA,rfl⟩
    · rintro ⟨⟨_,⟨A,ha⟩⟩,hp,rfl⟩
      exact ⟨A,ha,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hD

private theorem domination (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ)
    {q : V 2 → ℝ} (hq : q ∈ closure (hardForms f μ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∃ A ∈ exactClosure .void (iso 2 B μ) f,
      ∀ F, q F ≤ (1+δ)^2 * quad A F := by
  let B := 2*μ/(δ^2*(1-f))
  have hn := sub_pos.mpr hf'
  have hb : 0 < B := by unfold B; positivity
  have hcmp : 2*μ ≤ δ^2*B*(1-f) := by
    unfold B
    apply le_of_eq
    field_simp
  have hp := iso_pd 2 hb hm
  have hs : IsCompact (exactClosure .void (iso 2 B μ) f) :=
    ((theorem81 2 (Or.inl rfl) _ hp .void).2 f hf hf').2.2.1
  refine ⟨B,hb,closure_minimal ?_ (domination_closed hs ((1+δ)^2)) hq⟩
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨A,ha⟩ := response_exists c .void hp
  refine ⟨A,subset_closure (show A ∈ cellTensors .void (iso 2 B μ) f from ⟨c,hc,ha⟩),?_⟩
  exact fun F => Hard.upper le_rfl (hc.symm ▸ hf) (hc.symm ▸ hf') hm hb hd
    (by rw [hc]; exact hcmp) ha F

/-- Every pointwise limit of hard sheets satisfies the two upper bounds if
the limit is isotropic. No symmetry of the approximating cells is imposed. -/
theorem closure_bounds (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ)
    (hq : quad (iso 2 K M) ∈ closure (hardForms f μ)) :
    K ∈ Icc 0 (f*μ/(1-f)) ∧ M ∈ Icc 0 (f*μ/(2-f)) := by
  have hnn (F : V 2) : 0 ≤ quad (iso 2 K M) F := by
    have hs : IsClosed {q : V 2 → ℝ | 0 ≤ q F} :=
      isClosed_le continuous_const (continuous_apply F)
    refine closure_minimal ?_ hs hq
    rintro _ ⟨c,hc,rfl⟩
    apply (Hard.glb le_rfl (hc.symm ▸ hf) (hc.symm ▸ hf') hm F).2
    rintro _ ⟨z,_,rfl⟩
    exact Hard.nonneg_cost c hm z
  obtain ⟨hK,hM⟩ := (iso_isotropic 2 K M).nonneg (by decide) ⟨(iso_isotropic ..).1,hnn⟩
  have hb (δ : ℝ) (hδ : 0 < δ) :
      K / (1+δ)^2 ≤ f*μ/(1-f) ∧ M / (1+δ)^2 ≤ f*μ/(2-f) := by
    obtain ⟨B,hB,A,ha,hq'⟩ := domination hf hf' hm hq hδ
    have hp := iso_pd 2 hB hm
    have ht := ((theorem81 2 (Or.inl rfl) _ hp .void).2 f hf hf').1.1 A
    obtain ⟨_,R,Y,hR,hY,hblock⟩ := ht.mp ha
    let X := IsotropicPhase.law 2 (2*K/(1+δ)^2) (2*M/(1+δ)^2)
    have hx (F : V 2) : quad X F = quad (iso 2 K M) F / (1+δ)^2 := by
      unfold X IsotropicPhase.law
      rw [(iso_isotropic ..).2,(iso_isotropic ..).2]
      norm_num
      ring
    have ht' : test .void (iso 2 B μ) f X := by
      refine ⟨⟨(iso_isotropic ..).1,fun F => ?_⟩,R,Y,hR,hY,?_⟩
      · rw [hx]
        exact div_nonneg (hnn F) (sq_nonneg _)
      intro Z W
      have hqa : quad X (R.inverse Z) ≤ quad A (R.inverse Z) := by
        rw [hx,div_le_iff₀' (by positivity)]
        exact hq' _
      linarith only [hblock Z W,hqa]
    obtain ⟨h₁,h₂⟩ := (P14.test_rectangle (Or.inl rfl) .void hB hm
      (iso_isotropic 2 B μ) hf hf' (2*K/(1+δ)^2) (2*M/(1+δ)^2)).mp ht'
    obtain ⟨hu,hv⟩ := ElasticChecks.soft_bounds hf hf' hm hB
    have hu' := h₁.2.trans hu
    have hv' := h₂.2.trans hv
    rw [mul_div_assoc] at hu' hv'
    constructor <;> linarith only [hu',hv']
  exact ⟨⟨hK,ElasticChecks.remove_factor (fun δ hδ => (hb δ hδ).1)⟩,
    hM,ElasticChecks.remove_factor (fun δ hδ => (hb δ hδ).2)⟩

theorem hard_mem (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ)
    (hc : c.frac = f) (hi : incompressible c μ K M) :
    quad (iso 2 K M) ∈ hardForms f μ := by
  obtain ⟨T,ht,hg⟩ := hi
  rw [ht.eq_iso] at hg
  refine ⟨c,hc,?_⟩
  funext F
  have h := Hard.glb le_rfl (hc.symm ▸ hf) (hc.symm ▸ hf') hm F
  simp only [Hard.Trial,Hard.cost,and_assoc] at h
  exact (hg F).unique h

/-- The full isotropic rectangle among pointwise limits of sheets of one fixed
fraction. -/
theorem sheet_closure (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ) :
    quad (iso 2 K M) ∈ closure (hardForms f μ) ↔
      K ∈ Icc 0 (f*μ/(1-f)) ∧ M ∈ Icc 0 (f*μ/(2-f)) := by
  refine ⟨closure_bounds hf hf' hm,?_⟩
  rintro ⟨hk,ht⟩
  let Q := fun t : ℝ => quad (iso 2 (t*K) (t*M))
  have hQ : Continuous Q := by
    apply continuous_pi
    intro F
    simp only [Q,(iso_isotropic ..).2]
    fun_prop
  have htend : Tendsto Q (𝓝[<] 1) (𝓝 (quad (iso 2 K M))) := by
    simpa only [Q,one_mul] using hQ.continuousWithinAt (x := 1) (s := Iio (1:ℝ)) |>.tendsto
  refine mem_closure_of_tendsto htend ?_
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos,eventually_mem_nhdsWithin] with t ht0 ht1
  have hlt : t < 1 := ht1
  have h₁ : 0 < 1-f := by linarith
  have h₂ : 0 < 2-f := by linarith
  have hx : t*K ∈ Ico 0 (f*μ/(1-f)) :=
    ⟨mul_nonneg ht0.le hk.1,(mul_le_mul_of_nonneg_left hk.2 ht0.le).trans_lt
      (mul_lt_of_lt_one_left (by positivity) hlt)⟩
  have hy : t*M ∈ Ico 0 (f*μ/(2-f)) :=
    ⟨mul_nonneg ht0.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ht0.le).trans_lt
      (mul_lt_of_lt_one_left (by positivity) hlt)⟩
  obtain ⟨c,hc,_,hi⟩ := single_sheet hf hf' hm hx hy
  exact hard_mem hf hf' hm hc hi

end Milton.SheetChecks

namespace Milton.ElasticChecks
open Milton.Elastic Milton.Porous Set

/-- The two upper bounds apply to every isotropic hard sheet. -/
theorem sheet_rectangle {μ K M : ℝ} {c : Cell 2} (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < μ) (h : incompressible c μ K M) :
    0 ≤ K ∧ K ≤ c.frac*μ/(1-c.frac) ∧ 0 ≤ M ∧ M ≤ c.frac*μ/(2-c.frac) := by
  obtain ⟨⟨a,b⟩,e⟩ := SheetChecks.closure_bounds hf hf' hm
    (subset_closure (SheetChecks.hard_mem hf hf' hm rfl h))
  exact ⟨a,b,e⟩

/-- The set of shear moduli at a given fraction and at zero bulk.
Here we require finite boundary measure even for the approximating cells. -/
def fixedShears (f μ : ℝ) : Set ℝ :=
  {M | ∃ c : Cell 2, c.frac = f ∧ P8.finiteInterface c ∧ incompressible c μ 0 M}

/-- Sharp fixed-fraction upper bound. The endpoint is a supremum.
The theorem does not assert whether a single sheet attains the endpoint. -/
theorem fixed_shear_supremum {f μ : ℝ} (hf : 0 < f) (hf' : f < 1) (hm : 0 < μ) :
    Ioo 0 (f*μ/(2-f)) ⊆ fixedShears f μ ∧ IsLUB (fixedShears f μ) (f*μ/(2-f)) := by
  have hp : 0 < 2-f := by linarith
  have hu : 0 < f*μ/(2-f) := by positivity
  have hl : Ioo 0 (f*μ/(2-f)) ⊆ fixedShears f μ := by
    intro M hx
    have hs := div_pos hx.1 hm
    have ht : M / μ < f/(2-f) := by
      rw [div_lt_iff₀ hm]
      simpa only [div_mul_eq_mul_div] using hx.2
    obtain ⟨c,he,hfin,hi⟩ := P11.Transfer.prescribe hf hf' hs ht
    exact ⟨c,he,hfin,by simpa [mul_div_cancel₀ M hm.ne'] using hi μ hm⟩
  refine ⟨hl,⟨?_,?_⟩⟩
  · rintro M ⟨c,he,_,hc⟩
    rw [← he]
    exact (sheet_rectangle (he.symm ▸ hf) (he.symm ▸ hf') hm hc).2.2.2
  · intro r hr
    by_contra! h
    obtain ⟨m,h₁,h₂⟩ := exists_between (max_lt hu h)
    have hmem : m ∈ fixedShears f μ := hl ⟨(le_max_left _ _).trans_lt h₁,h₂⟩
    exact (not_lt.mpr (hr hmem)) ((le_max_right _ _).trans_lt h₁)

end Milton.ElasticChecks
