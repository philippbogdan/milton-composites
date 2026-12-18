import Milton.P9.PlanarEnds
import Milton.P9.PlanarEstimates

/-!
# Planar bar frames normal to a diagonal strain

The faces have unit tiles even as the side length tends to infinity.
Take the width and all stress bounds before choosing the period.
The geometric construction, the recovered stresses and every released
strain use the same family of bars.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.Bounds Set
open scoped InnerProductSpace

namespace Size
variable (g : Size)

theorem larger (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Size, s.a = g.a ∧ 100 ≤ δ*s.M := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max (2:ℝ) (100/δ))
  have h₂ : 2 ≤ (n:ℝ) := (le_max_left _ _).trans hn
  have h : 100/δ ≤ (n:ℝ) := (le_max_right _ _).trans hn
  refine ⟨⟨n,by exact_mod_cast h₂,g.a,g.pos,g.tiny⟩,rfl,?_⟩
  exact (div_le_iff₀' hδ).mp h

theorem tile {r : ℝ} (hr : r ∈ Icc (1/8) (g.M-1/8)) :
    ∃ k : Fin g.n, r ∈ Icc (k.val:ℝ) (k.val+1) := by
  have h₀ : 0 ≤ r := by linarith [hr.1]
  have hh : (⌊r⌋₊:ℝ) < g.M := by linarith [Nat.floor_le h₀,hr.2]
  unfold M at hh
  exact ⟨⟨⌊r⌋₊,by exact_mod_cast hh⟩,Nat.floor_le h₀,(Nat.lt_floor_add_one r).le⟩

theorem band_or_middle {t : ℝ} (ht : |t| < g.b) :
    (∃ β, |t - Diag.height g β| ≤ g.ρ) ∨ |t| ≤ g.b' := by
  rw [abs_lt] at ht
  unfold b at ht
  by_cases h : |t| ≤ g.b'
  · exact Or.inr h
  left
  have hl := lt_of_not_ge h
  unfold b' at hl
  rcases lt_or_ge t 0 with h₀|h₀
  · rw [abs_of_neg h₀] at hl
    refine ⟨false,?_⟩
    simp only [Diag.height,Bool.false_eq_true,↓reduceIte,abs_le]
    constructor <;> linarith [g.rpos]
  · rw [abs_of_nonneg h₀] at hl
    refine ⟨true,?_⟩
    simp only [Diag.height,↓reduceIte,abs_le]
    constructor <;> linarith [g.rpos]

theorem band_narrow {t : ℝ} (ht : |t| < g.b) : |t| < 12*g.a := by
  unfold b ρ at ht
  linarith [g.pos]

end Size

namespace Diag.Potential
variable (g : Size) {e : Pt} {T : V 2}

theorem collar_or_gap {r : ℝ} (hr : r ∈ Icc (1/8) (g.M-1/8)) :
    (∃ (k : Fin g.n) (σ : Bool), r ∈ Icc (start g k σ) (stop g k σ)) ∨
    ∃ h, |r - midway g h| ≤ g.ρ := by
  let j := ⌊2*r⌋₊
  have hlo : (j:ℝ) ≤ 2*r := Nat.floor_le (by linarith [hr.1])
  have hhi : 2*r < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 2*g.n := by
    have h : (j:ℝ) < 2*g.M := by linarith [hr.2]
    unfold Size.M at h
    exact_mod_cast h
  obtain ⟨k,σ,hk⟩ := lane_exists g j hj
  rcases lt_or_ge r (Diag.lane g k σ + g.ρ/2) with hl|hl
  · right
    have hp : 0 < j := by
      by_contra! hh
      have hz : j = 0 := by omega
      rw [hz,Nat.cast_zero] at hk
      unfold Size.ρ at hl
      linarith [hr.1,g.tiny]
    let h : Fin (2*g.n-1) := ⟨j-1,by omega⟩
    have he : h.val+1 = j := by change j-1+1 = j; omega
    have he' : (h.val:ℝ)+1 = j := by exact_mod_cast he
    refine ⟨h,?_⟩
    rw [midway,he',abs_le]
    constructor <;> linarith [g.rpos]
  rcases le_or_gt r (Diag.lane g k σ + 1/2 - g.ρ/2) with hu|hu
  · exact Or.inl ⟨k,σ,lane_mem g k σ hr.1 hl hu⟩
  right
  have hp : j < 2*g.n - 1 := by
    by_contra! hh
    have he : j+1 = 2*g.n := by omega
    have he' : (j:ℝ)+1 = 2*g.M := by unfold Size.M; exact_mod_cast he
    unfold Size.ρ at hu
    linarith [hr.2,g.tiny]
  refine ⟨⟨j,hp⟩,?_⟩
  change |r - ((j:ℝ)+1)/2| ≤ g.ρ
  rw [abs_le]
  constructor <;> linarith [g.rpos]

theorem strip (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (i : I) (x : Pt) (hs : |x i| < g.b) (hr : x (perp i) ∈ Icc 0 g.M)
    (hn : response g e T x ≠ 0) : Site g (piece g) (rod g e) x := by
  have ha := g.band_narrow hs
  rcases le_or_gt (x (perp i)) (1/8) with hl|hl
  · exact corner_site g he hT i false ha hr (by
      rw [Size.move_no,abs_of_nonneg hr.1]
      exact hl) hn
  rcases le_or_gt (g.M-1/8) (x (perp i)) with hu|hu
  · exact corner_site g he hT i true ha hr (by
      rw [Size.move_ax,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith) hn
  have ht : x (perp i) ∈ Icc (1/8) (g.M-1/8) := ⟨hl.le,hu.le⟩
  rcases g.band_or_middle hs with ⟨β,hβ⟩|hm
  · obtain ⟨k,hk⟩ := g.tile ht
    exact (channel_profiles g he hT i k β).site ⟨hβ,ht,hk⟩ hn
  rcases collar_or_gap g ht with ⟨k,σ,hk⟩|⟨h,hh⟩
  · have hx : Site g (piece g) (rod g e) (x+g.period i) := by
      apply Site.piece (some (i,k,σ))
      change _ ∈ collar g i k σ
      simpa [collar,Size.period] using And.intro hm hk
    simpa only [add_sub_cancel_right] using hx.sub_period i
  · exact (junction_profiles g i he hT h).site ⟨hm,hh,ht⟩ hn

theorem full (he : ∀ i, |e i| ≤ 1) (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ)
    (hl : Ready g e) {B : ℝ} (hb : ∀ x, ‖response g e T x‖ ≤ B) :
    Response g (piece g) (rod g e) T B (response g e T) :=
  (corners g he hT).response (chart_smooth _ _ _) hb (fun _ hx => Site.piece none hx)
    (strip g he hT) (axial g he hT hl)

theorem available (e : Pt) (he : ∀ i, |e i| ≤ 1) (hn : ‖diagV e‖ = 1) :
    Available (Submodule.span ℝ {diagV e})ᗮ := by
  let s : Size := ⟨2,le_rfl,1/10000,by norm_num,le_rfl⟩
  obtain ⟨B,hB,h⟩ := bound e s he
  refine ⟨max 2 B,by linarith [le_max_left (2:ℝ) B],fun δ hδ => ?_⟩
  obtain ⟨g,hg,hδ'⟩ := s.larger δ hδ
  have hr := ready g e he hn
  have hl : Layout g (piece g) (rod g e) (max 2 B) :=
    { hr.1 with slopes := fun a => (hr.1.slopes a).trans (le_max_left _ _) }
  refine ⟨g,Patch g,Rod g,inferInstance,inferInstance,piece g,rod g e,hδ',
    hl,hr.2,fun T hT ht => ?_⟩
  exact ⟨_,(full g he hT hr (h g hg T ht (corners g he hT))).mono (le_max_right _ _)⟩

end Diag.Potential
end Milton.P9.Planar

namespace Milton.P9
open Milton.Elastic Milton.Bounds

theorem planeDiagonal_core (e : X 2) (he : ∀ i, |e i| ≤ 1) (hn : ‖diagV e‖ = 1)
    (η : ℝ) (hη : 0 < η) :
    BarsOn (Submodule.span ℝ {diagV e})ᗮ (fun L K => cubic L K ∧ Core L η ⊆ K) :=
  (Planar.Diag.Potential.available e he hn).core η hη

theorem planeDiagonal : PlaneDiagonal := fun e he hn =>
  (Planar.Diag.Potential.available e he hn).bars

end Milton.P9
