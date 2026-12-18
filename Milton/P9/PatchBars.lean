import Milton.P9.PeriodLift
import Milton.P9.CompactMoments
import Milton.P9.BarGeometry

/-!
# Replacing straight segments in the periodic frame

All replacements are supported inside disjoint bars lying in the same
shifted period. The replacement in one bar agrees locally with the
global periodic sum, and this sum is locally zero on the old solid.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {ι : Type} [Fintype ι] {L : Lattice d} {a : X d}

structure OnBar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Bar d) (u : X d → E) : Prop where
  smooth : ContDiff ℝ ∞ u
  inside : tsupport u ⊆ interior q.region

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Bar d} {u v : X d → E}

theorem OnBar.compact (h : OnBar q u) : HasCompactSupport u :=
  q.compact.of_isClosed_subset (isClosed_tsupport _) (h.inside.trans interior_subset)

theorem OnBar.shift (h : OnBar q u) (hq : q.region ⊆ shifted L a) :
    tsupport u ⊆ shifted L a := h.inside.trans (interior_subset.trans hq)

theorem OnBar.sub (hu : OnBar q u) (hv : OnBar q v) :
    OnBar q (fun x => u x - v x) :=
  ⟨hu.smooth.sub hv.smooth,(tsupport_sub _ _).trans (union_subset hu.inside hv.inside)⟩

theorem OnBar.away (h : OnBar q u) (hq : q.region ⊆ shifted L a) {x : X d}
    (hx : x ∉ orbit L (interior q.region)) :
    lift L a u =ᶠ[𝓝 x] (fun _ => 0) :=
  notMem_tsupport_iff_eventuallyEq.mp
    (fun h' => hx (orbit_mono h.inside (lift_support (h.shift hq) h')))

end

def insertions {E : Type} [AddCommMonoid E] (L : Lattice d) (a : X d)
    (u : ι → X d → E) (x : X d) : E :=
  ∑ j, lift L a (u j) x

def patched {E : Type} [AddCommMonoid E] (L : Lattice d) (a : X d)
    (f : X d → E) (u : ι → X d → E) (x : X d) : E :=
  f x + insertions L a u x

variable {R : Submodule ℝ (V d)} {p : ℝ → ℝ} {B δ : ℝ}
  {c : Cell d} {K : Set (X d)} {q : ι → Bar d} {x : X d}

namespace BarFrame
variable (h : BarFrame R p B δ c K a q)
include h

theorem clear_orbit (hx : x ∈ c.solid) (j : ι) :
    x ∉ orbit c.lattice (interior (q j).region) := by
  rintro ⟨n,hn⟩
  change x + c.lattice (fun i => ↑(n i)) ∈ interior ((q j).homeo '' barBox d) at hn
  rw [← (q j).homeo.image_interior] at hn
  obtain ⟨z,hz,he⟩ := hn
  apply h.clear j z hz
  change (q j).homeo z ∈ c.solid
  rw [he]
  exact Eq.mpr (c.repeats n x) hx

theorem local_disjoint {j k : ι} (hjk : k ≠ j) (hx : x ∈ (q j).region) :
    x ∉ orbit c.lattice (interior (q k).region) := by
  intro hu
  have hk := (orbit_iff (h.stay k)).mp (orbit_mono interior_subset hu)
  rw [shifted_rep_self (h.stay j hx)] at hk
  exact disjoint_left.mp (h.separate hjk) hk hx

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ι → X d → E} {f : X d → E}

theorem insertions_local (hu : ∀ j, OnBar (q j) (u j)) {j : ι} (hx : x ∈ (q j).region) :
    insertions c.lattice a u =ᶠ[𝓝 x] u j := by
  have hr : ∀ᶠ y in 𝓝 x, ∀ k, k ≠ j → lift c.lattice a (u k) y = 0 := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k = j
    · exact Eventually.of_forall fun _ hne => (hne hk).elim
    · exact ((hu k).away (h.stay k) (h.local_disjoint hk hx)).mono fun _ hy _ => hy
  filter_upwards [hr,(shifted_open c.lattice a).mem_nhds (h.stay j hx)] with y hy hs
  rw [insertions,Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ => hy k)]
  exact lift_eq _ hs

theorem insertions_off (hu : ∀ j, OnBar (q j) (u j))
    (hx : ∀ j, x ∉ orbit c.lattice (interior (q j).region)) :
    insertions c.lattice a u =ᶠ[𝓝 x] (fun _ => 0) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j, lift c.lattice a (u j) y = 0 :=
    eventually_all.mpr fun j => (hu j).away (h.stay j) (hx j)
  filter_upwards [he] with y hy
  exact Finset.sum_eq_zero fun i _ => hy i

theorem patched_local (f : X d → E) (hu : ∀ j, OnBar (q j) (u j))
    {j : ι} (hx : x ∈ (q j).region) :
    patched c.lattice a f u =ᶠ[𝓝 x] (fun y => f y + u j y) :=
  (h.insertions_local hu hx).mono fun _ hy => congrArg (_ + ·) hy

theorem patched_solid (f : X d → E) (hu : ∀ j, OnBar (q j) (u j)) (hx : x ∈ c.solid) :
    patched c.lattice a f u =ᶠ[𝓝 x] f := by
  filter_upwards [h.insertions_off hu (h.clear_orbit hx)] with y hy
  rw [patched,hy,add_zero]

theorem patched_smooth (hf : ContDiff ℝ ∞ f) (hu : ∀ j, OnBar (q j) (u j)) :
    ContDiff ℝ ∞ (patched c.lattice a f u) := by
  unfold patched insertions
  exact hf.add (ContDiff.sum fun j _ =>
    lift_smooth (hu j).smooth ((hu j).shift (h.stay j)))

end
end BarFrame

section
variable {E : Type} [NormedAddCommGroup E]
  {u v : ι → X d → E} {f : X d → E}

theorem insertions_periodic (L : Lattice d) (a : X d) (u : ι → X d → E) :
    periodic L (insertions L a u) := by
  intro n x
  simp only [insertions,lift_periodic _ _ _ n x]

theorem patched_periodic (hp : periodic L f) (a : X d) (u : ι → X d → E) :
    periodic L (patched L a f u) := by
  intro n x
  simp only [patched,hp n x,insertions_periodic _ _ _ n x]

theorem patched_sub (L : Lattice d) (a : X d) (f : X d → E) (u v : ι → X d → E)
    (x : X d) :
    patched L a f u x - patched L a f v x =
      insertions L a (fun j y => u j y - v j y) x := by
  simp only [patched,insertions,lift,add_sub_add_left_eq_sub,Finset.sum_sub_distrib]

end

theorem divStress_sum {σ : ι → Field d} (hs : ∀ j, ContDiff ℝ ∞ (σ j)) (x : X d) :
    divStress (fun y => ∑ i, σ i y) x = ∑ i, divStress (σ i) x := by
  funext j
  rw [Finset.sum_apply]
  have he (k : Fin d) : (fun y => (∑ i, σ i y).val (j,k)) =
      fun y => ∑ i, (σ i y).val (j,k) := by
    funext y
    exact map_sum (coeff j k) _ _
  unfold divStress
  simp_rw [he,fun k => partialX_sum (u := fun i y => (σ i y).val (j,k)) Finset.univ
    (fun i _ => contDiff_coeff (hs i) j k)]
  exact Finset.sum_comm

structure BarStress (q : Bar d) (σ : Field d) : Prop extends OnBar q σ where
  div : ∀ x i, divStress σ x i = 0

theorem BarFrame.patched_stress (h : BarFrame R p B δ c K a q)
    {H : V d} {y : Field d} {σ : ι → Field d}
    (hy : ContDiff ℝ ∞ y) (hp : periodic c.lattice y) (hm : (∫ x, y x ∂c.avg) = H)
    (hd : ∀ x i, divStress y x i = 0) (hs : ∀ j, BarStress (q j) (σ j)) :
    let z := patched c.lattice a y σ
    ContDiff ℝ ∞ z ∧ periodic c.lattice z ∧ (∫ x, z x ∂c.avg) = H ∧
      ∀ x i, divStress z x i = 0 := by
  let g := fun j => lift c.lattice a (σ j)
  have hg (j : ι) : ContDiff ℝ ∞ (g j) :=
    lift_smooth (hs j).smooth ((hs j).shift (h.stay j))
  have hg' : ContDiff ℝ ∞ (insertions c.lattice a σ) := ContDiff.sum fun j _ => hg j
  have hzero (j : ι) : (∫ x, g j x ∂c.avg) = 0 := by
    unfold g Cell.avg
    rw [lift_integral ((subset_tsupport _).trans ((hs j).shift (h.stay j))),
      compact_div_zero (hs j).smooth (hs j).compact (hs j).div,smul_zero]
  have hdiv (j : ι) (x : X d) : divStress (g j) x = 0 := by
    unfold g
    rw [lift_div (hs j).smooth ((hs j).shift (h.stay j))]
    exact funext ((hs j).div _)
  refine ⟨h.patched_smooth hy (fun j => (hs j).toOnBar),patched_periodic hp _ _,?_,?_⟩
  · change (∫ x, y x + insertions c.lattice a σ x ∂c.avg) = H
    unfold Cell.avg at hm hzero ⊢
    rw [integral_add (integrable_period_continuous c.lattice hy.continuous)
      (integrable_period_continuous c.lattice hg'.continuous),hm]
    change H + (∫ x, ∑ j, g j x ∂periodMeasure c.lattice) = H
    rw [integral_finsetSum _ (fun j _ => integrable_period_continuous c.lattice (hg j).continuous)]
    simp only [hzero,Finset.sum_const_zero,add_zero]
  · intro x i
    have hz : divStress (insertions c.lattice a σ) x = 0 :=
      (divStress_sum hg x).trans (Finset.sum_eq_zero fun j _ => hdiv j x)
    change divStress (fun t => y t + insertions c.lattice a σ t) x i = 0
    rw [divStress_add hy hg',hz,add_zero,hd]

end Milton.P9
