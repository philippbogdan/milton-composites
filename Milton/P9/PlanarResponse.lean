import Milton.P9.PlanarStress

/-!
# Axial response from a finite family of profiles

In a gap the stress is a sum of the signed profiles of the bars crossing
that gap. Their disjointness recovers the exact profile on the whole
closed bar, including its two ends. The same formula localizes support.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Set Filter Topology
open scoped ContDiff

noncomputable def contribution (q : Bar 2) (t : ℝ) (x : Pt) : V 2 := by
  classical
  exact if x ∈ q.region then t • q.profile density (q.coord x) else 0

theorem contribution_out {q : Bar 2} {x : Pt} (hx : x ∉ q.region) (t : ℝ) :
    contribution q t x = 0 := by
  simp [contribution,hx]

theorem contribution_at (q : Bar 2) {z : Pt} (hz : z ∈ barBox 2) (t : ℝ) :
    contribution q t (q.point z) = t • q.profile density z := by
  have hh : q.point z ∈ q.region := ⟨z,hz,rfl⟩
  simp [contribution,hh]

namespace Size
variable {g : Size} {i : I} {d s r : ℝ} {x : Pt}

theorem bar_region (hs : |x i - s| ≤ g.ρ) (hr : |transverse i d x - r| ≤ g.ρ) :
    x ∈ (g.bar i d s r).region := by
  let z := (g.bar i d s r).coord x
  have he : (g.bar i d s r).point z = x := Bar.point_coord _ _
  rw [← he] at hs hr
  rw [point_ax,add_sub_cancel_left,abs_mul,abs_of_pos g.rpos] at hs
  rw [point_transverse,add_sub_cancel_left,abs_mul,abs_of_pos g.rpos] at hr
  apply (Bar.mem_region_iff _).mpr
  apply barBox_iff.mpr
  intro j
  rcases dir_cases i j with rfl|rfl
  · exact le_of_mul_le_mul_left (by simpa only [mul_one] using hs) g.rpos
  · exact le_of_mul_le_mul_left (by simpa only [mul_one] using hr) g.rpos

theorem contribution_bar (hs : |x i - s| ≤ g.ρ) (d r t : ℝ) :
    contribution (g.bar i d s r) t x =
      (t * density ((transverse i d x - r)/g.ρ)) • axisStress i d := by
  by_cases h : x ∈ (g.bar i d s r).region
  · obtain ⟨z,hz,rfl⟩ := h
    rw [contribution_at _ hz,point_profile,smul_smul,point_transverse,
      add_sub_cancel_left,mul_div_cancel_left₀ _ g.rpos.ne']
  have he : g.ρ < |transverse i d x - r| :=
    lt_of_not_ge fun hh => h (bar_region hs hh)
  have hh : 1/2 < |(transverse i d x - r)/g.ρ| := by
    rw [abs_div,abs_of_pos g.rpos,lt_div_iff₀ g.rpos]
    linarith [g.rpos]
  rw [contribution_out h,density_zero hh,mul_zero,zero_smul]

end Size

variable {A B J : Type} [Fintype B] {g : Size} {q : A → Bar 2} {p : B → A}
variable {i : I} {D : Set Pt} {y : Field 2}

def Profiles (g : Size) (q : A → Bar 2) (p : B → A) (i : I) (D : Set Pt) (y : Field 2) : Prop :=
  ∃ w : B → ℝ, ∀ x ∈ D, y x = ∑ a, contribution (q (p a)) (w a) (x+g.period i)

theorem Profiles.site (h : Profiles g q p i D y) {K : J → Set Pt} {x : Pt} (hx : x ∈ D)
    (hn : y x ≠ 0) : Site g K q x := by
  obtain ⟨w,hw⟩ := h
  by_contra hno
  apply hn
  rw [hw x hx]
  apply Finset.sum_eq_zero
  intro a _
  apply contribution_out
  intro ha
  have hs : Site g K q (x+g.period i) := Site.rod (p a) ha
  apply hno
  simpa only [add_sub_cancel_right] using hs.sub_period i

theorem Profiles.axial (h : Profiles g q p i D y)
    (hp : periodic g.L y) (hi : Function.Injective p)
    (hd : Pairwise fun a b => Disjoint (q a).region (q b).region) (b : B)
    (hh : ∀ z ∈ barBox 2, (q (p b)).point z - g.period i ∈ D) :
    Axial (q (p b)) y := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w b,fun z hz => ?_⟩
  have he := hw _ (hh z hz)
  rw [← Size.field_add_period hp i,sub_add_cancel] at he
  rw [he,Finset.sum_eq_single_of_mem b (Finset.mem_univ b),contribution_at _ hz]
  intro a _ ha
  exact contribution_out (fun hc => Set.disjoint_left.mp (hd (hi.ne ha))
    hc ⟨z,hz,rfl⟩) _

def weights (ρ : ℝ) (c : Bool → ℝ) (A B : ℝ) (u : Bool) : ℝ :=
  if u then -((B+A*c false)/(c true-c false))/ρ else (B+A*c true)/(c true-c false)/ρ

theorem signed_second {ρ : ℝ} (hr : 0 < ρ) (c : Bool → ℝ) (A B t : ℝ) :
    deriv (deriv (combine ρ (c false) (c true) A B)) t =
      ∑ u, weights ρ c A B u * density ((t - c u)/ρ) := by
  rw [combine_second hr,Fintype.sum_bool]
  simp only [weights,Bool.false_eq_true,↓reduceIte]
  ring

end Milton.P9.Planar
