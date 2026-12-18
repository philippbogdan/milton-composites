import Milton.P9.Response
import Milton.P9.Windows
import Milton.P9.Link
import Milton.P9.PeriodJoin

/-!
# Assembly on a separated array of windows

A generator occupies the central body, its own windows and correction
regions. Contributions in distinct windows have disjoint supports.
The compact network therefore has a bound independent of the number
of windows. Its zero collars around the bars of other generators are
part of the common pressure specification.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff
variable {d M : ℕ} {κ ι : Type} {A Z : Set (X d)} {L : Lattice d}
  {w B C : ℝ} {p : ℝ → ℝ} {W : κ × ι → Window d}

theorem orbit_avoid {S T : Set (X d)} (h : ∀ x ∈ S, x ∉ orbit L T) :
    ∀ x ∈ T, x ∉ orbit L S := by
  rintro x hx ⟨n,hn⟩
  exact h _ hn ((orbit_per L T n x).mpr (subset_orbit L T hx))

def arrayBar (W : κ × ι → Window d) (j : (κ × ι) × Bool) := (W j.1).bar j.2

structure WindowArray (L : Lattice d) (M : ℕ) (w B : ℝ) (A Z : Set (X d))
    (W : κ × ι → Window d) : Prop where
  bulk_inside : bulk d M w ⊆ openPeriod L
  bulk_base : bulk d M w ⊆ A
  core_inside : core d M w ⊆ bulk d M w
  fits : ∀ j, (W j).Fits B
  separate : Pairwise fun j k => Disjoint ((W j).zone B) ((W k).zone B)
  inside : ∀ j, (W j).zone B ⊆ shifted L (baseShift d w)
  base : ∀ j, (W j).solid B ⊆ A
  core_clear : ∀ j, ∀ x ∈ (W j).zone B, x ∉ orbit L (core d M w)
  bars_clear : ∀ j, ∀ x ∈ (arrayBar W j).region, x ∉ orbit L (bulk d M w)
  extra_inside : Z ⊆ shifted L (baseShift d w)
  extra_base : Z ⊆ A
  extra_core : ∀ x ∈ Z, x ∉ orbit L (core d M w)
  extra_clear : ∀ j, Disjoint Z (arrayBar W j).region

variable [Fintype ι]

structure NetworkStress (L : Lattice d) (M : ℕ) (w B : ℝ) (Z : Set (X d))
    (W : ι → Window d) (p : ℝ → ℝ) (C : ℝ) (S : V d)
    (σ : Field d) (F : X d → X d) (y : ι → Field d) (u : Field d) : Prop where
  central : Link L M w S σ F
  center_bound : ∀ x, ‖σ x‖ ≤ C
  carries : ∀ j, (W j).Carries B p C (y j)
  extra : ContDiff ℝ ∞ u
  support : tsupport u ⊆ Z
  extra_bound : ∀ x, ‖u x‖ ≤ C
  div : ∀ x, (∑ j, divStress (y j) x) + divStress u x = F x

namespace WindowArray
variable (h : WindowArray L M w B A Z W)
include h

omit [Fintype ι] in
theorem bar_stay (j : (κ × ι) × Bool) :
    (arrayBar W j).region ⊆ shifted L (baseShift d w) :=
  ((h.fits j.1).bar_inside j.2).trans (h.inside j.1)

omit [Fintype ι] in
theorem bar_separated : Pairwise fun j k => Disjoint (arrayBar W j).region (arrayBar W k).region := by
  rintro ⟨j,s⟩ ⟨k,t⟩ hjk
  by_cases he : j = k
  · subst k
    exact (h.fits j).bar_disjoint fun hst => hjk (Prod.ext rfl hst)
  · exact (h.separate he).mono ((h.fits j).bar_inside s) ((h.fits k).bar_inside t)

omit [Fintype ι] in
theorem bar_core (x : X d) (hx : x ∈ core d M w) (j : (κ × ι) × Bool) :
    x ∉ orbit L (arrayBar W j).region :=
  fun he => orbit_avoid (h.core_clear j.1) x hx
    (orbit_mono ((h.fits j.1).bar_inside j.2) he)

variable {k : κ} {S : V d} {σ u : Field d} {F : X d → X d} {y : ι → Field d}
  (hs : NetworkStress L M w B Z (fun j => W (k,j)) p C S σ F y u)
include hs

theorem sum_zero {j : κ × ι} {x : X d} (hx : x ∈ (W j).zone B)
    (a : ι) (ha : (k,a) ≠ j) : y a x = 0 := by
  exact image_eq_zero_of_notMem_tsupport fun he =>
    disjoint_left.mp (h.separate ha) ((hs.carries a).inside he) hx

theorem sum_bound (hc : 0 ≤ C) (x : X d) : ‖∑ j, y j x‖ ≤ C := by
  by_cases ha : ∃ j, y j x ≠ 0
  · obtain ⟨j,hj⟩ := ha
    have hz := (hs.carries j).inside (subset_tsupport _ hj)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun a _ han =>
      h.sum_zero hs hz a (fun he => han (congrArg Prod.snd he)))]
    exact (hs.carries j).bound x
  · push Not at ha
    simpa only [ha,Finset.sum_const_zero,norm_zero] using hc

theorem axial_sum (hc : 0 ≤ C) (j : (κ × ι) × Bool) :
    ∃ t : ℝ, |t| ≤ C ∧ ∀ z ∈ barBox d,
      (∑ i, y i ((arrayBar W j).point z)) + u ((arrayBar W j).point z) =
        t • (arrayBar W j).profile p z := by
  rcases j with ⟨⟨l,a⟩,s⟩
  let q := arrayBar W ((l,a),s)
  have hp (z) (hz : z ∈ barBox d) : q.point z ∈ q.region := ⟨z,hz,rfl⟩
  have hb (z) (hz : z ∈ barBox d) : q.point z ∈ (W (l,a)).zone B :=
    (h.fits _).bar_inside s (hp z hz)
  have hu (z) (hz : z ∈ barBox d) : u (q.point z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun he =>
      disjoint_left.mp (h.extra_clear ((l,a),s)) (hs.support he) (hp z hz)
  by_cases he : k = l
  · subst l
    obtain ⟨t,ht,he⟩ := (hs.carries a).axial s
    refine ⟨t,ht,fun z hz => ?_⟩
    change (∑ i, y i (q.point z)) + u (q.point z) = _
    rw [hu z hz,add_zero,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun i _ hi =>
      h.sum_zero hs (hb z hz) i (fun he => hi (congrArg Prod.snd he)))]
    exact he z hz
  · refine ⟨0,by rwa [abs_zero],fun z hz => ?_⟩
    change (∑ i, y i (q.point z)) + u (q.point z) = _
    rw [hu z hz,add_zero,zero_smul]
    exact Finset.sum_eq_zero fun i _ => h.sum_zero hs (hb z hz) i
      (fun e => he (congrArg Prod.fst e))

end WindowArray
end Milton.P9
