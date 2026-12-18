import Milton.P9.PlanarLanes

/-!
# Position of the oblique bars

Use a broad rectangle for separating different faces. Within a face,
the two rows of oblique bars lie at distinct heights. Each rod stays in
its assigned half tile, and its two ends lie on the prescribed pieces.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Set
variable {g : Size} {e z x : Pt} {i j : I} {k : Fin g.n} {σ u β : Bool}

structure InFace (g : Size) (i : I) (x : Pt) : Prop where
  normal : |x i - g.M| ≤ 9*g.a
  tangent : x (perp i) ∈ Icc (1/8) (g.M-1/8)

theorem InFace.stay (h : InFace g i x) : x ∈ shifted g.L (fun _ => g.w) := by
  rw [g.shifted_eq]
  apply Size.mem_square.mpr
  intro j
  unfold Size.w
  rcases dir_cases i j with rfl|rfl
  · obtain ⟨hl,hu⟩ := abs_le.mp h.normal
    constructor <;> linarith [g.pos,g.tiny,g.two]
  · constructor <;> linarith [h.tangent.1,h.tangent.2,g.pos,g.tiny]

theorem InFace.far (h : InFace g i x) : x ∉ g.core := by
  intro hx
  have he := (Size.mem_square.mp hx i).2
  unfold Size.w at he
  linarith [g.pos,(abs_le.mp h.normal).1]

theorem InFace.unique (h : InFace g i x) (h' : InFace g j x) : i = j := by
  rcases dir_cases i j with hji|hji
  · exact hji.symm
  subst j
  linarith [h.tangent.2,(abs_le.mp h'.normal).1,g.tiny]

theorem eta_pos (g : Size) : 0 < η g := by
  have := g.mpos
  unfold η
  positivity

theorem slope_bound (g : Size) (he : ∀ j, |e j| ≤ 1) (i : I) (σ β : Bool) :
    |slope g e i σ β| ≤ 2 := by
  have hs : |sgn σ| = 1 := by cases σ <;> norm_num [sgn]
  have hu : η g ≤ 1 := (div_le_iff₀ (pow_pos g.mpos 2)).mpr (by nlinarith [g.two])
  apply (abs_add_le _ _).trans
  rw [hs]
  split
  · rw [abs_mul,abs_of_pos (eta_pos g)]
    linarith [mul_le_of_le_one_right (eta_pos g).le (he i)]
  · norm_num

theorem oblique_bounds (hx : x ∈ (oblique g e i k σ u β).region) :
    |x i - g.M - height g β| ≤ g.ρ ∧
    |x (perp i) - (k.val + center σ u) - slope g e i σ β * (x i - g.M)| ≤ g.ρ := by
  obtain ⟨ha,hb⟩ := Size.region_bounds hx
  rw [sub_sub]
  refine ⟨ha,?_⟩
  rw [transverse] at hb
  convert hb using 2
  ring

theorem oblique_axial (hx : x ∈ (oblique g e i k σ u β).region) :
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

theorem oblique_tangent (he : ∀ j, |e j| ≤ 1)
    (hx : x ∈ (oblique g e i k σ u β).region) :
    x (perp i) ∈ Icc (lane g k σ + 3/16) (lane g k σ + 5/16) := by
  let c := slope g e i σ β * (x i - g.M)
  have hb : |c| ≤ 2*(9*g.a) := by
    unfold c; rw [abs_mul]
    exact mul_le_mul (slope_bound g he i σ β) (oblique_axial hx).2 (abs_nonneg _) (by norm_num)
  have ha : |x (perp i) - (k.val + center σ u) - c| ≤ g.ρ := (oblique_bounds hx).2
  have h₁ := abs_le.mp hb
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  unfold Size.ρ center at hl hr
  unfold lane
  cases u <;> norm_num at hl hr <;> constructor <;>
    linarith only [hl,hr,h₁.1,h₁.2,g.tiny]

theorem oblique_face (he : ∀ j, |e j| ≤ 1) (hx : x ∈ (oblique g e i k σ u β).region) :
    InFace g i x := by
  obtain ⟨hl,hr⟩ := oblique_tangent he hx
  obtain ⟨ha,hb⟩ := lane_bounds g k σ
  exact ⟨(oblique_axial hx).2,by constructor <;> linarith⟩

theorem oblique_transverse (he : ∀ j, |e j| ≤ 1) (hx : x ∈ (oblique g e i k σ u β).region) :
    x (perp i) ∈ Icc (start g k σ) (stop g k σ) := by
  obtain ⟨hl,hr⟩ := oblique_tangent he hx
  refine lane_mem g k σ (oblique_face he hx).tangent.1 ?_ ?_ <;>
    unfold Size.ρ <;> linarith [g.tiny]

theorem oblique_axis (g : Size) (e : Pt) (i : I) (k : Fin g.n) (σ u β : Bool) (z : Pt) :
    (oblique g e i k σ u β).point z i = g.M + height g β + g.ρ*z i :=
  g.point_ax _ _ _ _ _

theorem oblique_collar (he : ∀ j, |e j| ≤ 1) (hz : z ∈ barBox 2)
    (ht : (β = false ∧ 3/4 ≤ z i) ∨ (β = true ∧ z i ≤ -3/4)) :
    (oblique g e i k σ u β).point z ∈ collar g i k σ := by
  refine ⟨?_,oblique_transverse he ⟨z,hz,rfl⟩⟩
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

theorem tangent_block {y : ℝ} (h : y ∈ Icc (1/8) (g.M-1/8)) :
    g.b ≤ y ∧ y ≤ g.M - g.b := by
  unfold Size.b Size.ρ
  constructor <;> linarith [g.tiny,h.1,h.2]

theorem oblique_before (he : ∀ j, |e j| ≤ 1) (hz : z ∈ barBox 2)
    (ht : z i ≤ -3/4) :
    (oblique g e i k σ u false).point z ∈ g.block := by
  apply Size.mem_block.mpr
  intro j
  rcases dir_cases i j with rfl|rfl
  · rw [oblique_axis]
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (barBox_iff.mp hz j)).1 g.rpos.le
    have hu := mul_le_mul_of_nonneg_left ht g.rpos.le
    unfold Size.b; unfold Size.ρ at hl hu ⊢
    norm_num [height]
    constructor <;> linarith [g.pos,g.tiny,g.two]
  · exact tangent_block (oblique_face he (i := i) (k := k) (σ := σ)
      (u := u) (β := false) ⟨z,hz,rfl⟩).tangent

theorem oblique_after (he : ∀ j, |e j| ≤ 1) (hz : z ∈ barBox 2)
    (ht : 3/4 ≤ z i) :
    (oblique g e i k σ u true).point z - g.period i ∈ g.block := by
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
    exact tangent_block (oblique_face he (i := i) (k := k) (σ := σ)
      (u := u) (β := true) ⟨z,hz,rfl⟩).tangent

end Milton.P9.Planar.Diag
