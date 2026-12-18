import Milton.P8.Exterior
import Milton.P8.Forced
import Milton.P8.Endpoints
import Milton.P8.Contact
import Milton.P8.Packing
import Milton.P8.GlueFields

/-! The exterior is shared by all probes. Its constraint on the means
of complementary fields passes to every filling of its interior. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace
variable {d : ℕ} {p : Phase} {R : Submodule ℝ (V d)} {ε : ℝ}
  {c c' : Cell d} {K U : Set (X d)} {D A : Tensor d}

theorem Exterior.range (h : Exterior p R ε c K) (hL : c'.lattice = c.lattice)
    (hs : c'.solid ⊆ c.solid) (hD : pd D) (hA : response c' p D A) (F : V d) :
    A F ∈ R := by
  obtain ⟨y,hy,_⟩ := dual_exists hD hA F
  refine h.forced _ y ⟨primal_of_lattice hL.symm hy.1,?_⟩
  have hz := hy.2
  rw [show c'.avg = c.avg by simp only [Cell.avg,hL]] at hz
  filter_upwards [hz] with x hx using fun hx' => hx (mt (@hs x) hx')

theorem Exterior.large_frac (h : Exterior p R ε c K) : 1 - ε ≤ c.frac :=
  h.large.trans (measureReal_mono h.solid)

theorem Contact.exterior (h : Contact R ε c U) :
    Exterior .rigid R ε c (openPeriod c.lattice \ U) := by
  refine ⟨(isOpen_openPeriod _).sdiff h.closedU,sdiff_subset,?_,?_,by simp,h.forced,?_⟩
  · intro x hx
    exact by_contra fun hn => hx.2 (interior_subset (h.contains hn))
  · have hs : openPeriod c.lattice ⊆ (openPeriod c.lattice \ U) ∪ U := by
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inr hu
      · exact Or.inl ⟨hx,hu⟩
    have hm := (measureReal_mono (μ := c.avg) hs).trans (measureReal_union_le _ _)
    have hone : c.avg.real (openPeriod c.lattice) = 1 := openPeriod_mass _
    linarith only [hm, hone, h.small]
  · intro H hH
    obtain ⟨y,hy,hyU,he⟩ := h.recovery H hH
    exact ⟨y,hy,Eventually.of_forall (fun x hx => hyU x hx.2),he⟩

theorem RigidContact.exterior (h : RigidContact) (hd : dimOK d)
    (hbot : R ≠ ⊥) (htop : R ≠ ⊤) : ExteriorAvailable .rigid R := by
  intro δ hδ
  obtain ⟨a,S,ha⟩ := h d hd R hbot htop δ hδ
  exact ⟨a,_,ha.exterior⟩

theorem full_exterior (p : Phase) (L : Lattice d) (he : 0 ≤ ε) :
    Exterior p ⊤ ε (fullCell L) (openPeriod L) := by
  refine ⟨isOpen_openPeriod L,Subset.rfl,subset_univ _,?_,?_,fun _ _ _ => Submodule.mem_top,?_⟩
  · change 1 - ε ≤ (periodMeasure L).real (openPeriod L)
    rw [openPeriod_mass]
    exact sub_le_self _ he
  · intro _
    simp [finiteInterface,fullCell]
  · intro H _
    refine ⟨fun _ => H,⟨primal_const _ _ _,Eventually.of_forall (by simp [fullCell])⟩,
      Eventually.of_forall (by simp),?_⟩
    simpa using mul_nonneg he (sq_nonneg ‖H‖)

theorem top_exterior (p : Phase) : ExteriorAvailable p (⊤ : Submodule ℝ (V d)) :=
  fun _ he => ⟨_,_,full_exterior p (ContinuousLinearEquiv.refl ℝ _) he.le⟩

end Milton.P8
