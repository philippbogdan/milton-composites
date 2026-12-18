import Milton.P9.PlanarJunction
import Milton.P9.PlanarRigid

/-!
# The diagonal bars and their common corner

The end formulas control all points with transverse coordinate less
than one eighth from a corner. Every possible nonzero stress there is
in one of the two last negative collars, which carry the same motion.
-/

noncomputable section
namespace Milton.P9.Planar.Diag.Potential
open Milton.Elastic Milton.Bounds Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace
variable (g : Size) {e : Pt} {T : V 2}

theorem on_oblique (he : ∀ i, |e i| ≤ 1) (i : I) (k : Fin g.n) (σ u β : Bool)
    {z : Pt} (hz : z ∈ barBox 2) :
    (oblique g e i k σ u β).point z - g.period i ∈ channel g i k β := by
  have hx : (oblique g e i k σ u β).point z ∈ (oblique g e i k σ u β).region := ⟨z,hz,rfl⟩
  have hs := (oblique_bounds hx).1
  have hr := (oblique_face he hx).tangent
  have ht := oblique_tangent he hx
  have hh := shift_bounds σ
  unfold Diag.lane at ht
  simp only [channel,mem_ofPred_eq,Pi.sub_apply,Size.period,xy_ax,xy_tr,sub_zero]
  exact ⟨hs,hr,by constructor <;> linarith [ht.1,ht.2]⟩

theorem on_link (i : I) (h : Fin (2*g.n-1)) (u : Bool) {z : Pt}
    (hz : z ∈ barBox 2) : (link g i h u).point z - g.period i ∈ junction g i h := by
  have hx : (link g i h u).point z ∈ (link g i h u).region := ⟨z,hz,rfl⟩
  simp only [junction,mem_ofPred_eq,Pi.sub_apply,Size.period,xy_ax,xy_tr,sub_zero]
  exact ⟨link_band hx,(link_bounds hx).1,(link_face hx).tangent⟩

theorem axial (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (hl : Ready g e) (a : Rod g) : Axial (rod g e a) (response g e T) := by
  rcases a with ⟨i,k,σ,u,β⟩|⟨i,h,u⟩
  · have hi : Function.Injective (obliqueIndex g i k β) := by
      rintro ⟨u,v⟩ ⟨w,z⟩
      simp [obliqueIndex]
    exact (channel_profiles g he hT i k β).axial (response_per g he hT) hi hl.1.separate
      (σ,u) (fun _ hz => on_oblique g he i k σ u β hz)
  · have hi : Function.Injective (linkIndex g i h) := by
      intro a b
      simp [linkIndex]
    exact (junction_profiles g i he hT h).axial (response_per g he hT) hi hl.1.separate u
      (fun _ hz => on_link g i h u hz)

theorem vertex_germ (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (i : I) (k : Bool) {x : Pt} (hs : |x i| < 12*g.a)
    (hr : |g.move (perp i) k x (perp i)| ≤ 1/8) :
    chart g e T i =ᶠ[𝓝 x] fun y => vertex g e T (g.move (perp i) k y) := by
  have hw : |x i| < g.w := by unfold Size.w; linarith [g.pos]
  have hb : |g.move (perp i) k x (perp i)| < 1/7 := by linarith
  have hc : Continuous (fun y => |g.move (perp i) k y (perp i)|) := by
    unfold Size.move
    fun_prop
  filter_upwards [((continuous_apply i).abs.tendsto x).eventually (gt_mem_nhds hw),
    (hc.tendsto x).eventually (gt_mem_nhds hb)] with y hy hy'
  cases k
  · rw [Size.move_no] at hy' ⊢
    exact vertex_front g T he i hy.le hy'.le
  · rw [Size.move_yes]
    apply vertex_back g he hT i hy.le
    simpa [Size.period] using hy'.le

theorem vertex_flat (e : Pt) (T : V 2) {z : Pt}
    (h : 2*g.a < z 0 ∨ 2*g.a < z 1 ∨ (z 0 < g.a ∧ z 1 < g.a)) :
    ∃ a : ℝ, vertex g e T =ᶠ[𝓝 z] fun y => -quad T y + a*y 1 := by
  rcases h with h|h|⟨h₀,h₁⟩
  · refine ⟨0,?_⟩
    filter_upwards [((continuous_apply 0).tendsto z).eventually (lt_mem_nhds h)] with y hy
    rw [vertex,blend_high g hy.le]
    ring
  · refine ⟨0,?_⟩
    filter_upwards [((continuous_apply 1).tendsto z).eventually (lt_mem_nhds h)] with y hy
    rw [vertex,remnant_high g hy.le]
    ring
  · refine ⟨-moment g e T,?_⟩
    filter_upwards [((continuous_apply 0).tendsto z).eventually (gt_mem_nhds h₀),
      ((continuous_apply 1).tendsto z).eventually (gt_mem_nhds h₁)] with y hy₀ hy₁
    rw [vertex,blend_low g hy₀.le,remnant_low g hy₁.le]
    ring

theorem difference_flat (T : V 2) (a : ℝ) (v x : Pt) :
    airy (fun y : Pt => quad T y + (-quad T (y-v) + a*(y-v) 1)) x = 0 := by
  have hf : (fun y : Pt => quad T y + (-quad T (y-v) + a*(y-v) 1)) =
      fun y => (T.val (1,1)*v 0 - T.val (0,1)*v 1)*y 0 +
        (T.val (0,0)*v 1 - T.val (0,1)*v 0 + a)*y (perp 0) +
        (-quad T v - a*v 1) := by
    funext y
    simp only [quad,Pi.sub_apply,perp_zero]
    ring
  rw [hf,airy_affine]

theorem corner_bounds (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (i : I) (k : Bool) {x : Pt} (hs : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) (hr : |g.move (perp i) k x (perp i)| ≤ 1/8)
    (hn : response g e T x ≠ 0) :
    let z := g.move (perp i) k x
    z 0 ≤ 2*g.a ∧ z 1 ≤ 2*g.a ∧ (g.a ≤ z 0 ∨ g.a ≤ z 1) := by
  let z := g.move (perp i) k x
  have ha : ¬(2*g.a < z 0 ∨ 2*g.a < z 1 ∨ (z 0 < g.a ∧ z 1 < g.a)) := by
    intro h
    obtain ⟨a,hf⟩ := vertex_flat g e T h
    have hv := vertex_germ g he hT i k hs hr
    have hc : Continuous (g.move (perp i) k) := continuous_id.sub continuous_const
    apply hn
    rw [field_germ g he hT i hs ht (F := fun y => quad T y +
      (-quad T (g.move (perp i) k y) + a*g.move (perp i) k y 1)) (by
        filter_upwards [hv,(hc.tendsto x).eventually hf] with y hy hy'
        rw [hy,hy'])]
    exact difference_flat T a _ x
  push Not at ha
  change z 0 ≤ 2*g.a ∧ z 1 ≤ 2*g.a ∧ (g.a ≤ z 0 ∨ g.a ≤ z 1)
  exact ⟨ha.1,ha.2.1,or_iff_not_imp_left.mpr fun hh => ha.2.2 (lt_of_not_ge hh)⟩

theorem arm_site (e : Pt) (i : I) {z : Pt} (hs : g.a ≤ z i ∧ z i ≤ 2*g.a)
    (hr : -1/8 ≤ z (perp i) ∧ z (perp i) ≤ 2*g.a) :
    Site g (piece g) (rod g e) z := by
  let k : Fin g.n := ⟨g.n-1,by have := g.many; omega⟩
  have hk : k.val+1 = g.n := by change g.n - 1 + 1 = g.n; have := g.many; omega
  have hm : (k.val:ℝ)+1 = g.M := by unfold Size.M; exact_mod_cast hk
  have hl : start g k true = (k.val:ℝ) + 1/2 + g.ρ/2 := by simp [start,shift]
  have hh : stop g k true = g.M + g.b' := by simp [stop,hk]
  have hx : Site g (piece g) (rod g e) (z+g.period i+g.period (perp i)) := by
    apply Site.piece (some (i,k,true))
    change _ ∈ collar g i k true
    have hz : g.period (perp i) i = 0 := by simp [Size.period,xy]
    simp only [collar,mem_ofPred_eq,Pi.add_apply,hz,add_zero,hl,hh,mem_Icc,abs_le]
    simp only [Size.period,xy_ax,xy_tr,Size.b',Size.ρ]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [g.pos,g.tiny]
  simpa only [add_sub_cancel_right] using (hx.sub_period (perp i)).sub_period i

theorem corner_site (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (i : I) (k : Bool) {x : Pt} (hs : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) (hr : |g.move (perp i) k x (perp i)| ≤ 1/8)
    (hn : response g e T x ≠ 0) :
    Site g (piece g) (rod g e) x := by
  let z := g.move (perp i) k x
  obtain ⟨h₀,h₁,hc⟩ := corner_bounds g he hT i k hs ht hr hn
  have hl (j : I) : -1/8 ≤ z j := by
    rcases dir_cases i j with hj|hj <;> rw [hj]
    · have he' : z i = x i := by simpa [z] using g.move_tr (perp i) k x
      rw [he']
      linarith [(abs_lt.mp hs).1,g.tiny]
    · unfold z
      linarith [(abs_le.mp hr).1]
  have hz : Site g (piece g) (rod g e) z := by
    rcases hc with h|h
    · exact arm_site g e 0 ⟨h,h₀⟩ ⟨hl 1,h₁⟩
    · exact arm_site g e 1 ⟨h,h₁⟩ ⟨hl 0,h₀⟩
  cases k
  · simpa only [z,Size.move_no] using hz
  · simpa only [z,Size.move_yes,sub_add_cancel] using hz.add_period (perp i)

end Milton.P9.Planar.Diag.Potential
