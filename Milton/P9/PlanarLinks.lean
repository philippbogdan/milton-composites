import Milton.P9.PlanarOblique

/-!
# Tangential links

Each internal half-tile boundary has two tangential bars. The center
line lies a small positive distance outside the face. Its two end
plateaus meet the collars on either side of the boundary.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Set
variable {g : Size} {i : I} {x : Pt} {h : Fin (2*g.n-1)} {u : Bool}

theorem midway_bounds (g : Size) (h : Fin (2*g.n-1)) :
    1/2 ≤ midway g h ∧ midway g h ≤ g.M - 1/2 := by
  have h' : (h.val:ℝ) + 2 ≤ 2*g.M := by
    unfold Size.M
    exact_mod_cast (show h.val + 2 ≤ 2*g.n from by omega)
  unfold midway
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) h.val]

theorem link_bounds (hx : x ∈ (link g i h u).region) :
    |x (perp i) - midway g h| ≤ g.ρ ∧ |x i - g.M - cross g u| ≤ g.ρ := by
  obtain ⟨ha,hb⟩ := Size.region_bounds hx
  rw [sub_sub]
  exact ⟨ha,by simpa [transverse] using hb⟩

theorem link_axial (hx : x ∈ (link g i h u).region) :
    g.a ≤ x i - g.M ∧ x i - g.M ≤ 2*g.a := by
  obtain ⟨hl,hu⟩ := abs_le.mp (link_bounds hx).2
  unfold Size.ρ cross at hl hu
  cases u <;> norm_num at hl hu <;> constructor <;> linarith [g.pos]

theorem link_band (hx : x ∈ (link g i h u).region) :
    |x i - g.M| ≤ g.b' := by
  obtain ⟨hl,hu⟩ := link_axial hx
  unfold Size.b' Size.ρ
  exact abs_le.mpr ⟨by linarith [g.pos],by linarith [g.pos]⟩

theorem link_face (hx : x ∈ (link g i h u).region) : InFace g i x := by
  obtain ⟨hl,hu⟩ := link_axial hx
  obtain ⟨ha,hb⟩ := abs_le.mp (link_bounds hx).1
  obtain ⟨hc,hd⟩ := midway_bounds g h
  unfold Size.ρ at ha hb
  exact ⟨abs_le.mpr ⟨by linarith [g.pos],by linarith [g.pos]⟩,
    ⟨by linarith [g.tiny],by linarith [g.tiny]⟩⟩

theorem link_left (g : Size) (i : I) (h : Fin (2*g.n-1)) (u : Bool) :
    ∃ (k : Fin g.n) (σ : Bool), ∀ z ∈ barBox 2, z (perp i) ≤ -3/4 →
      (link g i h u).point z ∈ collar g i k σ := by
  obtain ⟨k,σ,hk⟩ := lane_exists g h.val (by omega)
  have hm : lane g k σ + 1/2 = midway g h := by rw [hk,midway]; ring
  refine ⟨k,σ,fun z hz ht => ?_⟩
  have hx : (link g i h u).point z ∈ (link g i h u).region := ⟨z,hz,rfl⟩
  refine ⟨link_band hx,lane_mem g k σ (link_face hx).tangent.1 ?_ ?_⟩
  · have ha := (abs_le.mp (link_bounds hx).1).1
    unfold Size.ρ at ha ⊢
    linarith [g.tiny]
  · rw [hm,link,Size.point_ax]
    linarith [mul_le_mul_of_nonneg_left ht g.rpos.le,g.rpos]

theorem link_right (g : Size) (i : I) (h : Fin (2*g.n-1)) (u : Bool) :
    ∃ (k : Fin g.n) (σ : Bool), ∀ z ∈ barBox 2, 3/4 ≤ z (perp i) →
      (link g i h u).point z ∈ collar g i k σ := by
  obtain ⟨k,σ,hk⟩ := lane_exists g (h.val+1) (by omega)
  have hm : lane g k σ = midway g h := by rw [hk,midway,Nat.cast_add,Nat.cast_one]
  refine ⟨k,σ,fun z hz ht => ?_⟩
  have hx : (link g i h u).point z ∈ (link g i h u).region := ⟨z,hz,rfl⟩
  refine ⟨link_band hx,lane_mem g k σ (link_face hx).tangent.1 ?_ ?_⟩
  · rw [hm,link,Size.point_ax]
    linarith [mul_le_mul_of_nonneg_left ht g.rpos.le,g.rpos]
  · have ha := (abs_le.mp (link_bounds hx).1).2
    unfold Size.ρ at ha ⊢
    linarith [g.tiny]

end Milton.P9.Planar.Diag
