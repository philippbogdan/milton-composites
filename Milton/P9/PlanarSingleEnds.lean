import Milton.P9.PlanarSingleBars

/-!
# The common corner and the retained stress

Each representation of the corner gives exactly the Hessian cofactor
of Z on the signed coordinates. The diagonal bars therefore transmit
the correct stress on their entire closed parameter squares.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.Bounds Milton.P11 Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {g : Size} {S : V 2} {B : ℝ} {x : Pt}

theorem airy_move {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (a x : Pt) :
    airy (fun z => f (z-a)) x = airy f (x-a) := by
  have ht {p : Pt → ℝ} (hp : ContDiff ℝ ∞ p) (j : I) :
      partialX j (fun z => p (z-a)) = fun z => partialX j p (z-a) := by
    funext z
    have hd := ((hp.differentiable (by simp) (z-a)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const a)).fderiv
    change fderiv ℝ (fun y => p (y-a)) z = _ at hd
    unfold partialX
    rw [hd]
    rfl
  simp only [airy,ht hf,ht (partialX_contDiff hf _)]

theorem vertex_germ (ha : Allowed g S B) (i : I) (k : Bool) (hs : |x i| < 12*g.a)
    (hr : |g.move (perp i) k x (perp i)| ≤ 1/8) :
    chart g S i =ᶠ[𝓝 x] fun y => vertex g S (g.move (perp i) k y) := by
  have hw : |x i| < g.w := by unfold Size.w; linarith [g.pos]
  have hb : |g.move (perp i) k x (perp i)| < 1/7 := by linarith
  have hc : Continuous (fun y => |g.move (perp i) k y (perp i)|) := by
    unfold Size.move
    fun_prop
  filter_upwards [((continuous_apply i).abs.tendsto x).eventually (gt_mem_nhds hw),
    (hc.tendsto x).eventually (gt_mem_nhds hb)] with y hy hy'
  cases k
  · rw [Size.move_no] at hy' ⊢
    exact front ha i hy.le hy'.le
  · rw [Size.move_yes]
    apply back ha i hy.le
    simpa [Size.period] using hy'.le

theorem vertex_field (ha : Allowed g S B) (i : I) (k : Bool) (hs : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) (hr : |g.move (perp i) k x (perp i)| ≤ 1/8) :
    response g S x = airy (Z g S) (g.move (perp i) k x) := by
  have h : vertex g S = fun y => Z g S y - quad S y := by funext; unfold vertex; ring
  have hh : ContDiff ℝ ∞ (vertex g S) := by rw [h]; exact (sm_Z g S).sub (quad_smooth S)
  rw [response,(corners ha).local_field (sm_chart g S) S hs ht,
    airy_add (quad_smooth S) (sm_chart g S i),airy_quad,airy_local (vertex_germ ha i k hs hr)]
  unfold Size.move
  rw [airy_move hh,h,airy_sub (sm_Z g S) (quad_smooth S),airy_quad]
  abel

theorem Z_support (g : Size) (S : V 2) (x : Pt) (hx : ∀ i, |x i| ≤ 1/8)
    (hn : airy (Z g S) x ≠ 0) : Site g (piece g) (rod g S) x := by
  suffices h : Site g (piece g) (rod g S) (x+g.period 0+g.period 1) by
    simpa only [add_sub_cancel_right] using (h.sub_period 1).sub_period 0
  rcases le_or_gt |x 0-cut g| g.ρ with hl|hl
  · obtain ⟨w,hw⟩ := Z_band g S
    by_contra hh
    apply hn
    rw [hw x hx hl]
    apply Finset.sum_eq_zero
    intro u _
    exact contribution_out (fun h => hh (Site.rod (Sum.inr u) h)) _
  · obtain ⟨i,hi⟩ := Z_site g S x hx hn hl
    exact Site.piece (some (i,true)) hi

theorem corner_site (ha : Allowed g S B) (i : I) (k : Bool) (hs : |x i| < 12*g.a)
    (ht : x (perp i) ∈ Icc 0 g.M) (hr : |g.move (perp i) k x (perp i)| ≤ 1/8)
    (hn : response g S x ≠ 0) : Site g (piece g) (rod g S) x := by
  rw [vertex_field ha i k hs ht hr] at hn
  have hb (j : I) : |g.move (perp i) k x j| ≤ 1/8 := by
    rcases dir_cases i j with hj|hj <;> rw [hj]
    · have he : g.move (perp i) k x i = x i := by simpa using g.move_tr (perp i) k x
      rw [he]
      linarith [g.tiny]
    · exact hr
  have hz := Z_support g S _ hb hn
  cases k
  · simpa only [Size.move_no] using hz
  · simpa only [Size.move_yes,sub_add_cancel] using hz.add_period (perp i)

theorem axial_link (ha : Allowed g S B) (hl : Ready g S B) (u : Bool) :
    Axial (link g u) (response g S) := by
  obtain ⟨w,hw⟩ := Z_band g S
  refine ⟨w u,fun z hz => ?_⟩
  let y := (link g u).point z
  let x := y-g.period 1-g.period 0
  have hy : y ∈ (link g u).region := ⟨z,hz,rfl⟩
  have hxy : x+g.period 0+g.period 1 = y := by unfold x; rw [sub_add_cancel,sub_add_cancel]
  have he (i : I) : x i = y i - g.M := by
    have h := corner_coord g x i
    rw [hxy] at h
    linarith
  have hx (i : I) : g.a ≤ x i ∧ x i ≤ 2*g.a := by rw [he]; exact link_corner hy i
  have hh (i : I) : |x i| ≤ 1/8 := by rw [abs_le]; constructor <;> linarith [hx i,g.tiny,g.pos]
  have hs : |x 0| < 12*g.a := by rw [abs_lt]; constructor <;> linarith [hx 0,g.pos]
  have ht : x (perp 0) ∈ Icc 0 g.M := by constructor <;> linarith [hx (perp 0),g.two,g.pos,g.tiny]
  have hr : |g.move (perp 0) false x (perp 0)| ≤ 1/8 := by rw [Size.move_no]; exact hh _
  have hb : |x 0-cut g| ≤ g.ρ := by rw [he]; exact (link_bounds hy).1
  have ha' := vertex_field ha 0 false hs ht hr
  rw [Size.move_no,hw x hh hb,hxy] at ha'
  change response g S y = _
  rw [← hxy,Size.field_add_period (per ha) 1,Size.field_add_period (per ha) 0,
    ha',Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · exact contribution_at _ hz _
  · intro b _ hbu
    have hne : (Sum.inr b : Rod g) ≠ Sum.inr u := fun e => hbu (Sum.inr.inj e)
    exact contribution_out (fun h => Set.disjoint_left.mp (hl.1.separate hne) h hy) _

theorem strip (ha : Allowed g S B) (i : I) (x : Pt) (hs : |x i| < g.b)
    (hr : x (perp i) ∈ Icc 0 g.M) (hn : response g S x ≠ 0) :
    Site g (piece g) (rod g S) x := by
  have ha' := g.band_narrow hs
  rcases le_or_gt (x (perp i)) (1/8) with h|h
  · exact corner_site ha i false ha' hr (by rw [Size.move_no,abs_of_nonneg hr.1]; exact h) hn
  rcases le_or_gt (g.M-1/8) (x (perp i)) with h'|h'
  · exact corner_site ha i true ha' hr (by
      rw [Size.move_ax,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith) hn
  have ht : x (perp i) ∈ Icc (1/8) (g.M-1/8) := ⟨h.le,h'.le⟩
  rcases g.band_or_middle hs with ⟨β,hβ⟩|hm
  · obtain ⟨k,hk⟩ := g.tile ht
    exact (profiles ha i k β).site ⟨hβ,ht,hk⟩ hn
  have hx : Site g (piece g) (rod g S) (x+g.period i) := by
    apply Site.piece (some (i,false))
    change _ ∈ collar g i
    simpa [collar,Size.period] using And.intro hm ht
  simpa only [add_sub_cancel_right] using hx.sub_period i

theorem full (ha : Allowed g S B) (hl : Ready g S B) {A : ℝ}
    (hb : ∀ x, ‖response g S x‖ ≤ A) :
    Response g (piece g) (rod g S) S A (response g S) := by
  refine (corners ha).response (sm_chart g S) hb (fun _ hx => Site.piece none hx)
    (strip ha) ?_
  rintro (⟨i,k,β⟩|u)
  · exact axial_oblique ha hl i k β
  · exact axial_link ha hl u

end Milton.P9.Planar.Single
