import Milton.P9.PlanarChannels
import Milton.P9.PlanarLinks

/-! Tangential bars between the collars. At every internal half-tile
junction both staircases are affine. Only the hinge profile contributes
to the Airy stress, giving two exact axial profiles. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.Bounds Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

theorem airy_transverse (i : I) (a b c v : ℝ) {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (x : Pt) :
    airy (fun y : Pt => a*y i + b*y (perp i) + c + v*F (y i)) x =
      (v * deriv (deriv F) (x i)) • axisStress (perp i) 0 := by
  have hc : ContDiff ℝ ∞ (fun y : Pt => y i) := by fun_prop
  have ht : ContDiff ℝ ∞ (fun y : Pt => F (y i)) := hf.comp hc
  have he := airy_ridge (perp i) 0 hf x
  simp only [transverse,perp_perp,zero_mul,sub_zero] at he
  have ha : ContDiff ℝ ∞ (fun y : Pt => a*y i + b*y (perp i) + c) := by fun_prop
  rw [airy_add ha (contDiff_const.mul ht),airy_affine,zero_add,airy_scale _ ht,he,smul_smul]

namespace Diag.Potential
variable (g : Size) (e : Pt) (T : V 2) (i : I)

def junction (h : Fin (2*g.n-1)) : Set Pt :=
  {x | |x i| ≤ g.b' ∧ |x (perp i) - midway g h| ≤ g.ρ ∧
    x (perp i) ∈ Icc (1/8) (g.M-1/8)}

def linkIndex (h : Fin (2*g.n-1)) (u : Bool) : Rod g := Sum.inr (i,h,u)

theorem stairs_gap (h : Fin (2*g.n-1)) :
    ∃ ℓ : Bool → ℝ, ∀ (σ : Bool) (t : ℝ), |t - midway g h| ≤ 1/8 →
      stairs (lane g σ) t = ℓ σ * t - (ℓ σ)^2/2 := by
  let k := (h.val+1)/2
  rcases (show h.val+1 = 2*k ∨ h.val+1 = 2*k+1 by unfold k; omega) with he|he
  · have hh : (h.val:ℝ)+1 = 2*k := by exact_mod_cast he
    have hm : midway g h = k := by unfold midway; linarith
    refine ⟨fun _ => k,fun σ t ht => stairs_flat g σ k ?_⟩
    rw [hm] at ht
    linarith
  · have hh : (h.val:ℝ)+1 = 2*k+1 := by exact_mod_cast he
    have hm : midway g h = k+1/2 := by unfold midway; linarith
    refine ⟨fun σ => if σ then k else (k:ℝ)+1,fun σ t ht => ?_⟩
    rw [hm,abs_le] at ht
    have hb : -1/6 ≤ t-↑(k:ℤ) ∧ t-↑(k:ℤ) ≤ 7/6 := by
      push_cast
      constructor <;> linarith
    rw [(lane_ok g σ).stairs_formula k hb.1 hb.2]
    push_cast
    cases σ
    · rw [lane_high g false (by norm_num [shift]; linarith : shift false + 3/10 ≤ t-k)]
      simp only [Bool.false_eq_true,↓reduceIte]
      ring
    · rw [lane_low g true (by norm_num [shift]; linarith : t-k ≤ shift true + 1/5)]
      simp

def along (ℓ : Bool → ℝ) :=
  -(load g e T i false * ℓ false * slope g e i false false +
    load g e T i true * ℓ true * slope g e i true false)

def across (ℓ : Bool → ℝ) := load g e T i false * ℓ false + load g e T i true * ℓ true

def constantTerm (ℓ : Bool → ℝ) :=
  -(load g e T i false * ℓ false ^ 2 + load g e T i true * ℓ true ^ 2)/2

def linkForce (ℓ : Bool → ℝ) := -(lag g e i * across g e T i ℓ)

theorem via_affine (h : Fin (2*g.n-1)) (ℓ : Bool → ℝ)
    (hℓ : ∀ (σ : Bool) (t : ℝ), |t - midway g h| ≤ 1/8 →
      stairs (lane g σ) t = ℓ σ * t - (ℓ σ)^2/2)
    (β : Bool) (x : Pt) (hp : ∀ σ, |path g e i σ β x - midway g h| ≤ 1/8) :
    via g e T i β x =
      along g e T i ℓ*x i + across g e T i ℓ*x (perp i) + constantTerm g e T i ℓ +
      (if β then linkForce g e T i ℓ * x i else 0) := by
  have hn : path g e i true β x - g.M ≤ -3/10 := by
    linarith [(abs_le.mp (hp true)).2,(midway_bounds g h).2]
  rw [via,hℓ _ _ (hp false),hℓ _ _ (hp true),adjust_low g hn]
  unfold path transverse along linkForce lag across constantTerm slope
  cases β <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

variable {e T}

theorem junction_germ (he : ∀ i, |e i| ≤ 1) (T : V 2) (h : Fin (2*g.n-1)) (ℓ : Bool → ℝ)
    (hℓ : ∀ (σ : Bool) (t : ℝ), |t - midway g h| ≤ 1/8 →
      stairs (lane g σ) t = ℓ σ * t - (ℓ σ)^2/2)
    {x : Pt} (hx : x ∈ junction g i h) :
    (fun y => quad T y + chart g e T i y) =ᶠ[𝓝 x] fun y =>
      along g e T i ℓ*y i + across g e T i ℓ*y (perp i) + constantTerm g e T i ℓ +
      linkForce g e T i ℓ * hinge g (y i) := by
  obtain ⟨hs,hr,ht⟩ := hx
  have hs' : |x i| < g.w := by
    unfold Size.b' at hs
    unfold Size.w
    linarith [g.pos,g.rpos]
  have hr' : |x (perp i) - midway g h| < 1/10 := by
    unfold Size.ρ at hr
    linarith [g.tiny]
  have hc : Continuous (fun y : Pt => |y (perp i) - midway g h|) :=
    ((continuous_apply _).sub continuous_const).abs
  filter_upwards [extra_germ g e T i ht,((continuous_apply i).abs.tendsto x).eventually
    (gt_mem_nhds hs'),(hc.tendsto x).eventually (gt_mem_nhds hr')] with y hy hy' hy''
  have hp (β σ : Bool) : |path g e i σ β y - midway g h| ≤ 1/8 := by
    have h₁ := path_add g he i σ β hy'.le
    have h₂ := abs_sub_le (path g e i σ β y) (y (perp i)) (midway g h)
    linarith
  rw [chart_total,hy,via_affine g e T i h ℓ hℓ true _ (hp true),
    via_affine g e T i h ℓ hℓ false _ (hp false),← blend_mul]
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

theorem junction_profiles (he : ∀ i, |e i| ≤ 1)
    (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) (h : Fin (2*g.n-1)) :
    Profiles g (rod g e) (linkIndex g i h) i (junction g i h) (response g e T) := by
  obtain ⟨ℓ,hℓ⟩ := stairs_gap g h
  refine ⟨fun u => linkForce g e T i ℓ * weights g.ρ (cross g) 1 0 u,fun x hx => ?_⟩
  have ha : |x i| < 12*g.a := by
    have hs := hx.1
    unfold Size.b' at hs
    linarith [g.pos,g.rpos]
  have ht := hx.2.2
  have hr : x (perp i) ∈ Icc 0 g.M := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [field_germ g he hT i ha hr (junction_germ g i he T h ℓ hℓ hx),
    airy_transverse _ _ _ _ _ (hinge_smooth g),hinge,signed_second g.rpos (cross g),
    Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u _
  have hz : |(x+g.period i) (perp i) - midway g h| ≤ g.ρ := by
    simpa [Size.period] using hx.2.1
  have hf : transverse (perp i) 0 (x+g.period i) - (g.M + cross g u) = x i-cross g u := by
    simp [transverse,Size.period]
    ring
  simp only [linkIndex,rod,link]
  rw [Size.contribution_bar hz,hf,mul_assoc]

end Diag.Potential
end Milton.P9.Planar
