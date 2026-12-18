import Milton.P9.PlanarCornerBound
import Milton.P9.PlanarResponse

/-!
# Local stress at the cut through the corner

The transition through the opening is a ridge function plus an
affine function. The Airy stress there is exactly the sum of the two
bar contributions. Away from the opening its support lies on the arms.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff
variable (g : Size) (S : V 2)

theorem D_airy (x : Pt) : airy (D g S) x = 0 := by
  have he : D g S = fun z : Pt => (-step S / g.M)*z 0 +
      (-step S / g.M)*z (perp 0) + (-step S / 2) := by
    funext z
    rw [D_affine,transverse_sum,perp_zero,mul_add]
  rw [he,airy_affine]

theorem Z_under (x : Pt) (hx : x 0 ≤ 2*g.a) (hy : x 1 ≤ g.a) :
    Z g S x = D g S x := by
  rw [Z,cornerBase,C_zero g (show x 0 ≤ 3*g.a by linarith [g.pos]),
    C_zero g (show x 1 ≤ 3*g.a by linarith [g.pos]),
    beamPair_zero g S x (by linarith)]
  ring

theorem Z_opening (x : Pt) (hx : g.a ≤ x 0) (hx' : x 0 ≤ 2*g.a) :
    Z g S x = D g S x - beamPair g S (transverse 0 (-1) x) := by
  rcases le_total (x 1) g.a with hy|hy
  · rw [Z_under g S x hx' hy,beamPair_zero g S x (by linarith),sub_zero]
  · rw [Z,ξ_one g hx,ξ_one g hy]
    ring

theorem Z_cut (x : Pt) (hb : |x 0-cut g| ≤ g.ρ) :
    airy (Z g S) x =
    -deriv (deriv (beamPair g S)) (transverse 0 (-1) x) • axisStress 0 (-1) := by
  have hl := abs_le.mp hb
  unfold cut Size.ρ at hl
  have hx : g.a < x 0 := by linarith [g.pos]
  have hx' : x 0 < 2*g.a := by linarith [g.pos]
  have he : Z g S =ᶠ[𝓝 x] fun y => D g S y - beamPair g S (transverse 0 (-1) y) := by
    have ht : ContinuousAt (fun z : Pt => z 0) x := (continuous_apply _).continuousAt
    filter_upwards [ht.eventually (lt_mem_nhds hx),ht.eventually (gt_mem_nhds hx')]
      with y hy hy'
    exact Z_opening g S y hy.le hy'.le
  rw [airy_local he,airy_sub (g := fun y => beamPair g S (transverse 0 (-1) y))
    (sm_D g S) ((sm_beamPair g S).comp (transverse_smooth 0 (-1))),
    D_airy,airy_ridge 0 (-1) (sm_beamPair g S),zero_sub,neg_smul]

theorem corner_coord (x : Pt) (i : I) :
    (x+g.period 0+g.period 1) i = x i + g.M := by
  rcases dir_cases 0 i with rfl|rfl <;> simp [Size.period,xy]

theorem Z_band :
    ∃ w : Bool → ℝ, ∀ x : Pt, (∀ i, |x i| ≤ 1/8) → |x 0-cut g| ≤ g.ρ →
    airy (Z g S) x = ∑ u, contribution (link g u) (w u) (x+g.period 0+g.period 1) := by
  let w := weights g.ρ (center g) (-step S / g.M) (-step S / 2)
  refine ⟨fun u => -w u,?_⟩
  intro x _ hx
  have hs : |(x+g.period 0+g.period 1) 0-(g.M+cut g)| ≤ g.ρ := by
    rw [corner_coord,show x 0+g.M-(g.M+cut g)=x 0-cut g by ring]
    exact hx
  rw [Z_cut g S x hx,beamPair,signed_second g.rpos (center g),← Finset.sum_neg_distrib,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u _
  have he : transverse 0 (-1) (x+g.period 0+g.period 1) - (2*g.M+center g u) =
      transverse 0 (-1) x - center g u := by
    rw [transverse_sum,corner_coord,corner_coord,transverse_sum]
    ring
  rw [link,Size.contribution_bar hs,he,neg_mul]

theorem Z_site (x : Pt) (hx : ∀ i, |x i| ≤ 1/8) (hn : airy (Z g S) x ≠ 0)
    (ho : g.ρ < |x 0-cut g|) : ∃ i, x+g.period 0+g.period 1 ∈ arm g i := by
  have ht (i : I) : ContinuousAt (fun z : Pt => z i) x := (continuous_apply _).continuousAt
  have hh (i : I) : x i ≤ 4*g.a := by
    by_contra! he
    have hz : Z g S =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(ht i).eventually (lt_mem_nhds he)] with y hy
      exact Z_high g S i y hy.le
    exact hn ((airy_local hz).trans (airy_const _ _))
  rcases lt_abs.mp ho with h|h
  · refine ⟨0,?_⟩
    simp only [arm,↓reduceIte,mem_ofPred_eq,neg_div,corner_coord,add_sub_cancel_right,mem_Icc]
    exact ⟨⟨by linarith [g.rpos],hh 0⟩,(abs_le.mp (hx 1)).1,hh 1⟩
  · have hy : g.a ≤ x 1 := by
      by_contra! he
      have hx' : x 0 < 2*g.a := by unfold cut at h; linarith [g.pos,g.rpos]
      have hz : Z g S =ᶠ[𝓝 x] D g S := by
        filter_upwards [(ht 0).eventually (gt_mem_nhds hx'),(ht 1).eventually (gt_mem_nhds he)]
          with y hy hy'
        exact Z_under g S y hy.le hy'.le
      exact hn ((airy_local hz).trans (D_airy g S x))
    refine ⟨1,?_⟩
    simp only [arm,one_ne_zero,↓reduceIte,mem_ofPred_eq,neg_div,corner_coord,add_sub_cancel_right,mem_Icc]
    exact ⟨⟨(abs_le.mp (hx 0)).1,by linarith [g.rpos]⟩,hy,hh 1⟩

end Milton.P9.Planar.Single
