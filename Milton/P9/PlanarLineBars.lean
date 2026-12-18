import Milton.P9.PlanarLinePatches
import Milton.P9.PlanarOblique

/-!
# Oblique bars and the pair across the corner

Transverse motion along each oblique bar costs at most 9Ba in the
tangential coordinate. At the shared corner both coordinates of each
diagonal bar stay between M+a and M+2a. The cut is on the first axis,
with the horizontal arm to its left and the vertical arm to its right.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set
variable {g : Size} {S : V 2} {B : ℝ} {z x : Pt} {i : I} {k : Fin g.n} {u β : Bool}

theorem oblique_bounds (hx : x ∈ (oblique g S i k β).region) :
    |x i - g.M - height g β| ≤ g.ρ ∧
    |x (perp i) - (k.val + 1/2) - slope g S i β * (x i - g.M)| ≤ g.ρ := by
  obtain ⟨ha,hb⟩ := Size.region_bounds hx
  rw [sub_sub]
  refine ⟨ha,?_⟩
  rw [transverse] at hb
  convert hb using 2
  ring

theorem oblique_axial (hx : x ∈ (oblique g S i k β).region) :
    7*g.a ≤ |x i - g.M| ∧ |x i - g.M| ≤ 9*g.a := by
  obtain ⟨hl,hu⟩ := abs_le.mp (oblique_bounds hx).1
  unfold Size.ρ height at hl hu
  cases β
  · norm_num at hl hu
    rw [abs_of_neg (show x i - g.M < 0 by linarith [g.pos])]
    constructor <;> linarith [g.pos]
  · norm_num at hl hu
    rw [abs_of_pos (show 0 < x i - g.M by linarith [g.pos])]
    constructor <;> linarith [g.pos]

theorem oblique_tangent (hA : Allowed g S B)
    (hx : x ∈ (oblique g S i k β).region) :
    x (perp i) ∈ Icc (k.val + 3/8 : ℝ) (k.val + 5/8) := by
  let c := slope g S i β * (x i - g.M)
  have hb : |c| ≤ B*(9*g.a) := by
    unfold c; rw [abs_mul]
    exact mul_le_mul (hA.slopes i β) (oblique_axial hx).2 (abs_nonneg _) (by linarith [hA.two])
  have ha : |x (perp i) - (k.val + 1/2) - c| ≤ g.ρ := (oblique_bounds hx).2
  have h₁ := abs_le.mp hb
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  unfold Size.ρ at hl hr
  constructor <;> linarith only [hl,hr,h₁.1,h₁.2,g.tiny,hA.small]

theorem oblique_face (hA : Allowed g S B) (hx : x ∈ (oblique g S i k β).region) :
    Diag.InFace g i x := by
  obtain ⟨hl,hr⟩ := oblique_tangent hA hx
  have hk : (k.val:ℝ) + 1 ≤ g.M := by unfold Size.M; exact_mod_cast k.isLt
  exact ⟨(oblique_axial hx).2,by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]⟩

theorem oblique_axis (g : Size) (S : V 2) (i : I) (k : Fin g.n) (β : Bool) (z : Pt) :
    (oblique g S i k β).point z i = g.M + height g β + g.ρ*z i :=
  g.point_ax _ _ _ _ _

theorem oblique_collar (hA : Allowed g S B) (hz : z ∈ barBox 2)
    (ht : (β = false ∧ 3/4 ≤ z i) ∨ (β = true ∧ z i ≤ -3/4)) :
    (oblique g S i k β).point z ∈ collar g i := by
  refine ⟨?_,(oblique_face hA ⟨z,hz,rfl⟩).tangent⟩
  rw [oblique_axis]
  obtain ⟨hl,hu⟩ := abs_le.mp (barBox_iff.mp hz i)
  have h₁ := mul_le_mul_of_nonneg_left hl g.rpos.le
  have h₂ := mul_le_mul_of_nonneg_left hu g.rpos.le
  unfold Size.b'; unfold Size.ρ at h₁ h₂ ⊢
  apply abs_le.mpr
  rcases ht with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · have h₃ := mul_le_mul_of_nonneg_left ht g.rpos.le
    unfold Size.ρ at h₃
    norm_num [height]
    constructor <;> linarith [g.pos]
  · have h₃ := mul_le_mul_of_nonneg_left ht g.rpos.le
    unfold Size.ρ at h₃
    norm_num [height]
    constructor <;> linarith [g.pos]

theorem oblique_before (hA : Allowed g S B) (hz : z ∈ barBox 2)
    (ht : z i ≤ -3/4) :
    (oblique g S i k false).point z ∈ g.block := by
  apply Size.mem_block.mpr
  intro j
  rcases dir_cases i j with rfl|rfl
  · rw [oblique_axis]
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (barBox_iff.mp hz j)).1 g.rpos.le
    have hu := mul_le_mul_of_nonneg_left ht g.rpos.le
    unfold Size.b; unfold Size.ρ at hl hu ⊢
    norm_num [height]
    constructor <;> linarith [g.pos,g.tiny,g.two]
  · exact Diag.tangent_block (oblique_face hA (i := i) (k := k)
      (β := false) ⟨z,hz,rfl⟩).tangent

theorem oblique_after (hA : Allowed g S B) (hz : z ∈ barBox 2)
    (ht : 3/4 ≤ z i) :
    (oblique g S i k true).point z - g.period i ∈ g.block := by
  apply Size.mem_block.mpr
  intro j
  rcases dir_cases i j with rfl|rfl
  · rw [Pi.sub_apply,oblique_axis,Size.period,xy_ax]
    have hl := mul_le_mul_of_nonneg_left ht g.rpos.le
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp (barBox_iff.mp hz j)).2 g.rpos.le
    unfold Size.b; unfold Size.ρ at hl hu ⊢
    norm_num [height]
    constructor <;> linarith [g.pos,g.tiny,g.two]
  · rw [Pi.sub_apply,Size.period,xy_tr,sub_zero]
    exact Diag.tangent_block (oblique_face hA (i := i) (k := k)
      (β := true) ⟨z,hz,rfl⟩).tangent

theorem link_bounds (hx : x ∈ (link g u).region) :
    |x 0 - g.M - cut g| ≤ g.ρ ∧ |x 0 + x 1 - (2*g.M + center g u)| ≤ g.ρ := by
  obtain ⟨ha,hb⟩ := Size.region_bounds hx
  rw [sub_sub]
  refine ⟨ha,?_⟩
  simpa [transverse,add_comm] using hb

theorem link_corner (hx : x ∈ (link g u).region) (j : I) :
    g.a ≤ x j - g.M ∧ x j - g.M ≤ 2*g.a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (link_bounds hx).1
  obtain ⟨h₃,h₄⟩ := abs_le.mp (link_bounds hx).2
  unfold Size.ρ cut center at *
  fin_cases j <;> cases u <;> norm_num at h₃ h₄ ⊢ <;>
    constructor <;> linarith only [h₁,h₂,h₃,h₄,g.pos]

theorem link_axis (g : Size) (u : Bool) (z : Pt) :
    (link g u).point z 0 = g.M + cut g + g.ρ*z 0 :=
  g.point_ax _ _ _ _ _

theorem link_left (g : Size) (u : Bool) (hz : z ∈ barBox 2) (ht : z 0 ≤ -3/4) :
    (link g u).point z ∈ arm g 1 := by
  have hc (j : I) := link_corner (g := g) (u := u) (x := (link g u).point z) ⟨z,hz,rfl⟩ j
  simp only [arm,one_ne_zero,ite_false,mem_ofPred_eq,mem_Icc]
  refine ⟨⟨by linarith [(hc 0).1,g.pos],?_⟩,(hc 1).1,by linarith [(hc 1).2,g.pos]⟩
  rw [link_axis]
  linarith [mul_le_mul_of_nonneg_left ht g.rpos.le,g.rpos]

theorem link_right (g : Size) (u : Bool) (hz : z ∈ barBox 2) (ht : 3/4 ≤ z 0) :
    (link g u).point z ∈ arm g 0 := by
  have hc (j : I) := link_corner (g := g) (u := u) (x := (link g u).point z) ⟨z,hz,rfl⟩ j
  simp only [arm,ite_true,mem_ofPred_eq,mem_Icc]
  refine ⟨⟨?_,by linarith [(hc 0).2,g.pos]⟩,by linarith [(hc 1).1,g.pos],
    by linarith [(hc 1).2,g.pos]⟩
  rw [link_axis]
  linarith [mul_le_mul_of_nonneg_left ht g.rpos.le,g.rpos]

end Milton.P9.Planar.Single
