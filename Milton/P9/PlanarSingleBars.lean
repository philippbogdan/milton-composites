import Milton.P9.PlanarSingleBound

/-! The two oblique families realize the same normalized transverse
profile on every bar. Off the bar regions the profile already vanishes. -/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.Bounds Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {g : Size} {S : V 2} {B : ℝ} {x : Pt}

theorem per (ha : Allowed g S B) : periodic g.L (response g S) :=
  (corners ha).per (sm_chart g S) S

theorem field_germ (ha : Allowed g S B) (i : I) (hs : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) {F : Pt → ℝ}
    (he : (fun y => quad S y + chart g S i y) =ᶠ[𝓝 x] F) :
    response g S x = airy F x :=
  (corners ha).germ_field (sm_chart g S) hs ht he

theorem chart_germ (g : Size) (S : V 2) (i : I) {β : Bool}
    (hs : |x i-height g β| ≤ g.ρ) (hr : x (perp i) ∈ Icc (1/8) (g.M-1/8)) :
    (fun y => quad S y + chart g S i y) =ᶠ[𝓝 x] through g S i β := by
  have hlo : 4*g.a < x (perp i) := by linarith [hr.1,g.tiny]
  have hhi : x (perp i) < g.M+g.a/2 := by linarith [hr.2,g.pos]
  have ht := ((continuous_apply (perp i)).tendsto x).eventually (Ioo_mem_nhds hlo hhi)
  cases β
  · have h : x i < 3*g.a := by
      simp only [height,Bool.false_eq_true,↓reduceIte,Size.ρ,abs_le] at hs
      linarith [g.pos]
    filter_upwards [ht,((continuous_apply i).tendsto x).eventually
      (gt_mem_nhds h)] with y hy hy'
    rw [chart,side,Z_high g S _ _ hy.1.le,end_zero g S _ _ hy.2.le,C_zero g hy'.le]
    ring
  · have h : 4*g.a < x i := by
      simp only [height,↓reduceIte,Size.ρ,abs_le] at hs
      linarith [g.pos]
    filter_upwards [ht,((continuous_apply i).tendsto x).eventually
      (lt_mem_nhds h)] with y hy hy'
    rw [chart,side,side,Z_high g S _ _ hy.1.le,end_zero g S _ _ hy.2.le,C_one g hy'.le]
    ring

def channel (g : Size) (i : I) (k : Fin g.n) (β : Bool) : Set Pt :=
  {x | |x i-height g β| ≤ g.ρ ∧ x (perp i) ∈ Icc (1/8) (g.M-1/8) ∧
    x (perp i) ∈ Icc (k.val:ℝ) (k.val+1)}

def barIndex (g : Size) (i : I) (k : Fin g.n) (β : Bool) (_ : Unit) : Rod g :=
  Sum.inl (i,k,β)

theorem through_airy (g : Size) (S : V 2) (i : I) (β : Bool) (x : Pt) :
    airy (through g S i β) x = (weight g S i β *
      deriv (deriv (stairs (lane g))) (path g S i β x)) • axisStress i (slope g S i β) := by
  have h := (lane_ok g).stairs_smooth
  have hc : ContDiff ℝ ∞ (fun y => stairs (lane g) (path g S i β y)) :=
    h.comp (transverse_smooth _ _)
  unfold through
  rw [airy_scale _ hc,path,airy_ridge _ _ h,smul_smul]

theorem profiles (ha : Allowed g S B) (i : I) (k : Fin g.n) (β : Bool) :
    Profiles g (rod g S) (barIndex g i k β) i (channel g i k β) (response g S) := by
  refine ⟨fun _ => weight g S i β / g.ρ,?_⟩
  rintro x ⟨hs,hr,hk⟩
  have hax : |x i| < 12*g.a := Diag.Potential.band_axial g (β := β) hs
  have ht : x (perp i) ∈ Icc 0 g.M := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [field_germ ha i hax ht (chart_germ g S i hs hr),through_airy,Fintype.sum_unique]
  have hc := abs_le.mp (cross_small ha i β (Diag.Potential.face_inner g hax))
  have hl : -1/8 ≤ path g S i β x - k.val := by unfold path transverse; linarith [hk.1]
  have hu : path g S i β x - k.val ≤ 9/8 := by unfold path transverse; linarith [hk.2]
  have hz : |(x+g.period i) i - (g.M + height g β)| ≤ g.ρ := by
    simp only [Pi.add_apply,Size.period,xy_ax]
    rw [show x i+g.M-(g.M+height g β) = x i-height g β by ring]
    exact hs
  have hr' : transverse i (slope g S i β) (x + g.period i) -
      ((k.val:ℝ) + 1/2 - slope g S i β*g.M) = path g S i β x - k.val - 1/2 := by
    simp [path,transverse,Size.period]
    ring
  rw [(lane_ok g).stairs_second k.val hl hu,lane,beam_second g.rpos]
  simp only [barIndex,rod,oblique]
  rw [Size.contribution_bar hz,hr',← mul_div_assoc,div_mul_eq_mul_div]

theorem on_oblique (ha : Allowed g S B) (i : I) (k : Fin g.n) (β : Bool)
    {z : Pt} (hz : z ∈ barBox 2) :
    (oblique g S i k β).point z - g.period i ∈ channel g i k β := by
  have hx : (oblique g S i k β).point z ∈ (oblique g S i k β).region := ⟨z,hz,rfl⟩
  have hs := (oblique_bounds hx).1
  have hr := (oblique_face ha hx).tangent
  have ht := oblique_tangent ha hx
  simp only [channel,mem_ofPred_eq,Pi.sub_apply,Size.period,xy_ax,xy_tr,sub_zero]
  exact ⟨hs,hr,by constructor <;> linarith [ht.1,ht.2]⟩

theorem axial_oblique (ha : Allowed g S B) (hl : Ready g S B) (i : I) (k : Fin g.n)
    (β : Bool) : Axial (oblique g S i k β) (response g S) :=
  (profiles ha i k β).axial (per ha) (fun _ _ _ => Subsingleton.elim _ _)
    hl.1.separate () (fun _ hz => on_oblique ha i k β hz)

end Milton.P9.Planar.Single
