import Milton.P8.CubicalBoundary
import Milton.P8.Exterior
import Milton.P8.Dual
import Milton.Common.Certificates.StressCutoff

/-! Isolated elastic material for the zero target. A single large closed
cube per period has a finite interface, and permits exact release of
every loading. The argument uses a compact symmetric stress correction
in the rigid case and an affine displacement cutoff in the porous case. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {p : Phase} {L : Lattice d} {c : Cell d} {K : Set (X d)}
namespace Isolated

def loadMap (F : V d) : X d →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => ∑ j, F.val (i,j) * x j
    map_add' := by
      intro x y
      funext i
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      funext i
      simp [Finset.mul_sum, mul_left_comm]
  }

theorem loadMap_apply (F : V d) (i j : Fin d) :
    loadMap F (Pi.single j 1) i = F.val (i,j) := by
  change (∑ k, F.val (i,k) * (Pi.single j (1 : ℝ) : X d) k) = _
  simp [Pi.single_apply]

theorem jac_loadMap (F : V d) (x : X d) : sym (jac (loadMap F) x) = F := by
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨i,j⟩
  change (fderiv ℝ (loadMap F) x (Pi.single j 1) i +
    fderiv ℝ (loadMap F) x (Pi.single i 1) j) / 2 = F.val (i,j)
  rw [(loadMap F).hasFDerivAt.fderiv, loadMap_apply, loadMap_apply, F.property j i]
  ring

theorem strain_cutoff (hK : IsCompact K) (hk : K ⊆ openCube d) (F : V d) :
    ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ tsupport w ⊆ openCube d ∧
      ∀ x ∈ K, sym (jac w x) = F := by
  obtain ⟨ζ,hζ,_,hu,_,he⟩ := Milton.smooth_cutoff hK (isOpen_openCube _) hk
  let w := fun x => ζ x • loadMap F x
  refine ⟨w,hζ.smul (loadMap F).contDiff,?_,?_⟩
  · refine Subset.trans (closure_minimal ?_ (isClosed_tsupport ζ)) hu
    intro x hx
    apply subset_tsupport
    change ζ x ≠ 0
    exact fun hz => hx (by simp [w,hz])
  · intro x hx
    have heq : w =ᶠ[𝓝 x] (loadMap F) := by
      filter_upwards [he x hx] with y hy
      exact show ζ y • loadMap F y = _ by rw [hy, one_smul]
    have heq' : jac w x = jac (loadMap F) x := by
      unfold jac
      rw [heq.fderiv_eq]
    rw [heq', jac_loadMap]

theorem correction (hd : dimOK d) (q : Patch c.lattice) (hK : IsCompact K)
    (hk : K ⊆ openCube d) (p : Phase) (F : V d) :
    ∃ z, primal c p 0 z ∧ ∀ x, q.coord (wrap c.lattice x) ∈ K → z x = F := by
  cases p with
  | void =>
    obtain ⟨w,hw,hg,hval⟩ := strain_cutoff hK hk F
    let u := fun y => q.side • q.liftField w y
    have hu : ContDiff ℝ 1 u := ((q.contDiff_liftField hg hw).const_smul _).of_le (by simp)
    have hp : periodic c.lattice u := by
      intro n x
      simp only [u, q.periodic_liftField w n x]
    refine ⟨_,strain_smooth c 0 hu hp,?_⟩
    intro x hx
    rw [zero_add, show jac u x = _ from q.jac_scaled hg hw x]
    exact hval _ hx
  | rigid =>
    obtain ⟨τ,hτ,_,hg,hdiv,hval,hm⟩ := StressPotential.constant_cutoff hK
      (isOpen_openCube _) hk F hd
    have hmean : (∫ x, q.liftField τ x ∂c.avg) = 0 := by
      change (∫ x, q.liftField τ x ∂periodMeasure c.lattice) = 0
      rw [q.integral_liftField hg hτ.continuous,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
          by_contra fun hn => hx (hg (subset_tsupport τ hn))), hm, smul_zero]
    exact ⟨q.liftField τ,stress_smooth c 0 (q.contDiff_liftField hg hτ)
      (q.periodic_liftField τ) hmean (q.liftField_div_free hg hτ hdiv),
      fun x hx => hval _ hx⟩

def cell (q : Patch L) : Cell d where
  lattice := L
  solid := wrap L ⁻¹' closedPatch q
  measurable := (isClosed_wrap_patch q).measurableSet.nullMeasurableSet
  repeats n x := by simp only [mem_preimage, wrap_add]

theorem forced (hd : dimOK d) (q q' : Patch L)
    (hsub : closedPatch q' ⊆ q.region) (H : V d) (y : Field d)
    (hy : dual (cell q') p H y) : H ∈ (⊥ : Submodule ℝ (V d)) := by
  have hk : q.coord '' closedPatch q' ⊆ openCube d := by
    rintro _ ⟨x,hx,rfl⟩
    exact q.mem_region.mp (hsub hx)
  obtain ⟨z,hz,hval⟩ := correction (c := cell q') hd q
    ((isCompact_closedPatch q').image q.continuous_coord) hk p H
  have hz' := primal_sub (primal_const (cell q') p H) hz
  rw [sub_zero] at hz'
  have hw := dual_work hz' hy
  have hw' : ⟪H,H⟫_ℝ = 0 := by
    rw [← hw]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem₀ (cell q').measurable] with x hx
    have he : z x = H := hval x ⟨_,hx,rfl⟩
    change ⟪H - z x,y x⟫_ℝ = 0
    rw [he,sub_self,inner_zero_left]
  exact show H = 0 from inner_self_eq_zero.mp hw'

theorem large_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ q q' : Patch (standardLattice d), closedPatch q' ⊆ q.region ∧
      1-ε ≤ q'.share := by
  have ht : Continuous (fun a : ℝ => a^d * a^d) :=
    (continuous_id.pow d).mul (continuous_id.pow d)
  have hlim : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), 1-ε < a^d * a^d :=
    ((ht.tendsto 1).eventually_const_lt (by simpa using sub_lt_self 1 hε)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := ((show ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), a ∈ Ioo (0:ℝ) 1
    from Ioo_mem_nhdsLT zero_lt_one).and hlim).exists
  let q : Patch (standardLattice d) := {
    base := fun _ => (1-a)/2
    side := a
    side_pos := ha
    inside := by
      intro x hx
      rw [openPeriod_standard, mem_openCube]
      intro i
      change 0 < (1-a)/2 + a*x i ∧ (1-a)/2 + a*x i < 1
      have hx' : x i ≤ 1 := hx.2 i
      exact ⟨add_pos_of_pos_of_nonneg (half_pos (sub_pos.mpr ha')) (mul_nonneg ha.le (hx.1 i)),
        by nlinarith⟩
  }
  refine ⟨q,q.shrink a ha ha'.le,q.closed_shrink_subset a ha ha'.le ha',?_⟩
  rw [Patch.share_shrink, q.share_eq, openPeriod_standard, measureReal_def, volume_openCube,
    ENNReal.toReal_one, div_one]
  exact ha''.le

end Isolated

theorem exterior_bot (hd : dimOK d) (p : Phase) : ExteriorAvailable p (⊥ : Submodule ℝ (V d)) := by
  intro ε hε
  obtain ⟨q,q',hsub,hlarge⟩ := Isolated.large_pair (d := d) hε
  let c := Isolated.cell q'
  refine ⟨c,q'.region,q'.isOpen_region,q'.region_subset,?_,hlarge,
    fun _ => finiteInterface_patch hd c q' rfl,Isolated.forced hd q q' hsub,?_⟩
  · intro x hx
    change wrap (standardLattice d) x ∈ closedPatch q'
    rw [wrap_eq_self (q'.region_subset hx)]
    exact region_subset_closedPatch q' hx
  · intro H hH
    change H = 0 at hH
    subst H
    exact ⟨fun _ => 0,⟨primal_const c p.other 0, Eventually.of_forall fun _ _ => rfl⟩,
      Eventually.of_forall (fun _ _ => rfl), by simp⟩

end Milton.P8
