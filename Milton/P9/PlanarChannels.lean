import Milton.P9.PlanarTransfer

/-! A channel runs across the gap between one collar and the adjacent
rigid block. Its exact stress formula determines all four oblique bars
of the tile. -/

noncomputable section
namespace Milton.P9.Planar.Diag.Potential
open Milton.Elastic Milton.Bounds Set Filter Topology
open scoped ContDiff InnerProductSpace
variable (g : Size) (e : Pt) (T : V 2)

def response : Field 2 := g.field T (chart g e T)
def channel (i : I) (k : Fin g.n) (β : Bool) : Set Pt :=
  {x | |x i-height g β| ≤ g.ρ ∧ x (perp i) ∈ Icc (1/8) (g.M-1/8) ∧
    x (perp i) ∈ Icc (k.val:ℝ) (k.val+1)}

def obliqueIndex (i : I) (k : Fin g.n) (β : Bool) (a : Bool × Bool) : Rod g :=
  Sum.inl (i,k,a.1,a.2,β)

theorem band_axial {t : ℝ} {β : Bool} (hx : |t - height g β| ≤ g.ρ) :
    |t| < 12*g.a := by
  rw [abs_le] at hx
  unfold Size.ρ at hx
  rw [abs_lt]
  cases β <;> simp only [height,Bool.false_eq_true,↓reduceIte] at hx <;>
    constructor <;> linarith [g.pos]

theorem face_inner {s : ℝ} (h : |s| < 12*g.a) : |s| ≤ g.w := by
  unfold Size.w
  linarith [g.pos]

theorem extra_zero (i : I) {x : Pt} (hl : 2*g.a ≤ x (perp i))
    (hr : x (perp i) ≤ g.M+g.a) : extra g e T i x = 0 := by
  have hu : x (perp i)-g.M ≤ g.a := by linarith
  unfold extra
  split
  · rw [hinge_low g hu,remnant_high g hl]
    ring
  · rw [blend_low g hu,blend_high g hl]
    ring

theorem extra_germ (i : I) {x : Pt} (hr : x (perp i) ∈ Icc (1/8) (g.M-1/8)) :
    extra g e T i =ᶠ[𝓝 x] fun _ => 0 := by
  have hlo : 2*g.a < x (perp i) := by linarith [hr.1,g.tiny]
  have hhi : x (perp i) < g.M+g.a := by linarith [hr.2,g.pos]
  filter_upwards [((continuous_apply (perp i)).tendsto x).eventually
    (Ioo_mem_nhds hlo hhi)] with y hy
  exact extra_zero g e T i hy.1.le hy.2.le

theorem via_germ (i : I) {β : Bool} {x : Pt}
    (hs : |x i-height g β| ≤ g.ρ) (hr : x (perp i) ∈ Icc (1/8) (g.M-1/8)) :
    (fun y => quad T y + chart g e T i y) =ᶠ[𝓝 x] via g e T i β := by
  cases β
  · have h : x i < g.a := by
      simp only [height,Bool.false_eq_true,↓reduceIte,Size.ρ,abs_le] at hs
      linarith [g.pos]
    filter_upwards [extra_germ g e T i hr,((continuous_apply i).tendsto x).eventually
      (gt_mem_nhds h)] with y hy hy'
    rw [chart_total,hy,blend_low g hy'.le]
    ring
  · have h : 2*g.a < x i := by
      simp only [height,↓reduceIte,Size.ρ,abs_le] at hs
      linarith [g.pos]
    filter_upwards [extra_germ g e T i hr,((continuous_apply i).tendsto x).eventually
      (lt_mem_nhds h)] with y hy hy'
    rw [chart_total,hy,blend_high g hy'.le]
    ring

variable {e T}

theorem response_per (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) :
    periodic g.L (response g e T) := (corners g he hT).per (chart_smooth _ _ _) T

theorem field_germ (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (i : I) {x : Pt} (hs : |x i| < 12*g.a) (hr : x (perp i) ∈ Icc 0 g.M)
    {F : Pt → ℝ} (h : (fun y => quad T y + chart g e T i y) =ᶠ[𝓝 x] F) :
    response g e T x = Milton.P11.airy F x :=
  (corners g he hT).germ_field (chart_smooth _ _ _) hs hr h

theorem channel_profiles (he : ∀ i, |e i| ≤ 1)
    (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) (i : I) (k : Fin g.n) (β : Bool) :
    Profiles g (rod g e) (obliqueIndex g i k β) i (channel g i k β) (response g e T) := by
  refine ⟨fun a => obliqueWeight g e T i k β a.1 a.2,?_⟩
  rintro x ⟨hs,hr,hk⟩
  have ha := band_axial g hs
  have ht : x (perp i) ∈ Icc 0 g.M := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [field_germ g he hT i ha ht (via_germ g e T i hs hr),via_airy,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  have hp := abs_le.mp (path_add g he i σ β (face_inner g ha))
  rw [relay_second g e T i k σ β (by linarith [hk.1]) (by linarith [hk.2]),Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u _
  have hz : |(x+g.period i) i - (g.M + height g β)| ≤ g.ρ := by
    simp only [Pi.add_apply,Size.period,xy_ax]
    rw [show x i+g.M-(g.M+height g β) = x i-height g β by ring]
    exact hs
  have ht' : transverse i (slope g e i σ β) (x + g.period i) -
      ((k.val:ℝ) + center σ u - slope g e i σ β*g.M) =
      path g e i σ β x - k.val - center σ u := by
    simp [path,transverse,Size.period]
    ring
  simp only [obliqueIndex,rod,oblique]
  rw [Size.contribution_bar hz,ht']

end Milton.P9.Planar.Diag.Potential
