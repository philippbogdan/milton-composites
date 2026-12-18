import Milton.P9.Motion
import Milton.P9.PatchBars
import Milton.P9.Normalized
import Milton.P9.BarInterior
import Milton.P9.TrialEstimate

/-!
# Matching end translations

An inserted displacement is first given on the whole space. Its
difference from the old displacement vanishes on both end plateaus.
Cut off that difference strictly inside the bar, leaving its derivative
unchanged on the prescribed part of the solid. Continuity of the
derivative gives the same matching at the two closed ends.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {q : Bar d} {J : Set (X d)} {E : V d}
  {w m : X d → X d} {u v : X d}

theorem barBox_closure (d : ℕ) : closure (interior (barBox d)) = barBox d := by
  have he : barBox d = Metric.closedBall (0 : X d) 1 := by
    ext x
    rw [barBox_iff,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Real.norm_eq_abs]
  rw [he,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]

theorem JointSet.compact {i : Fin d} (h : JointSet i J) : IsCompact J :=
  (barBox_compact d).of_isClosed_subset h.closed h.inside

theorem JointSet.middle (h : JointSet q.i J) :
    ∃ ζ : X d → ℝ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ interior q.region ∧
      ∀ z ∈ J, |z q.i| ≤ 3/4 → ζ =ᶠ[𝓝 (q.point z)] (fun _ => 1) := by
  let K := J ∩ {z : X d | |z q.i| ≤ 3/4}
  have hk : IsCompact K := h.compact.inter_right
    (isClosed_le (continuous_apply q.i).abs continuous_const)
  have ht : q.point '' K ⊆ interior q.region := by
    rintro _ ⟨z,⟨hz,he⟩,rfl⟩
    apply q.point_interior
    apply interior_barBox_iff.mpr
    intro j
    by_cases hj : j = q.i
    · subst j
      exact lt_of_le_of_lt he (by norm_num)
    · exact h.lateral z hz j hj
  obtain ⟨ζ,hs,_,hs',_,he⟩ := smooth_cutoff (hk.image q.smooth_point.continuous)
    isOpen_interior ht
  exact ⟨ζ,hs,hs',fun z hz ht => he _ ⟨z,⟨hz,ht⟩,rfl⟩⟩

theorem strain_agree {x : X d} (hm : ContDiff ℝ ∞ m)
    (he : w =ᶠ[𝓝 x] (fun y => u + m y - Motion.gradientMap E y)) :
    trialStrain E w x = sym (jac m x) := by
  have hd : HasFDerivAt (fun y => u + m y - Motion.gradientMap E y)
      (fderiv ℝ m x - Motion.gradientMap E) x :=
    (((hm.differentiable (by simp) x).hasFDerivAt).const_add u).sub
      (Motion.gradientMap E).hasFDerivAt
  have hj (i j : Fin d) : jac w x i j = jac m x i j - E.val (i,j) := by
    rw [jac,he.fderiv_eq,hd.fderiv]
    change jac m x i j - Motion.gradientMap E (Pi.single j 1) i = _
    rw [Motion.gradientMap_basis]
  ext ⟨i,j⟩
  change E.val (i,j) + (jac w x i j + jac w x j i)/2 = (jac m x i j + jac m x j i)/2
  rw [hj,hj,E.property j i]
  ring

def Bar.matching (q : Bar d) (E : V d) (w : X d → X d) (u v : X d) : Prop :=
  ∀ z ∈ barBox d,
    let t := w (q.point z) + Motion.gradientMap E (q.point z)
    (z q.i ≤ -3/4 → t = u) ∧ (3/4 ≤ z q.i → t = u + v)

theorem motion_insert (hw : ContDiff ℝ ∞ w) (hj : JointSet q.i J)
    (ha : q.matching E w u v) (hm : ContDiff ℝ ∞ m)
    (hlo : ∀ z, z q.i ≤ -3/4 → m (q.point z) = 0)
    (hhi : ∀ z, 3/4 ≤ z q.i → m (q.point z) = v) :
    ∃ r : X d → X d, OnBar q r ∧ ∀ z ∈ J,
      trialStrain E (fun x => w x + r x) (q.point z) = sym (jac m (q.point z)) := by
  obtain ⟨ζ,hs,ht,hj'⟩ := hj.middle
  let g := fun x => u + m x - Motion.gradientMap E x
  let r := fun x => ζ x • (g x - w x)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add hm).sub (Motion.gradientMap E).contDiff
  have hr : OnBar q r := by
    refine ⟨hs.smul (hg.sub hw),?_⟩
    apply Subset.trans _ ht
    apply closure_mono
    intro x hx he
    exact hx (by simp [r,he])
  let W := fun x => w x + r x
  let F := fun z => trialStrain E W (q.point z)
  let G := fun z => sym (jac m (q.point z))
  let S := {z : X d | |z q.i| ≤ 3/4} ∪ {z | F z = G z}
  have hF : Continuous F := (trialStrain_continuous (e := E) (hw.add hr.smooth)).comp
    q.smooth_point.continuous
  have hG : Continuous G := (symMap d).continuous.comp
    ((continuous_jac (hm.of_le (by simp))).comp q.smooth_point.continuous)
  have hsc : IsClosed S :=
    (isClosed_le (continuous_apply q.i).abs continuous_const).union (isClosed_eq hF hG)
  have he (x : X d) (hx : x ∈ q.region) (hd : 3/4 < |q.coord x q.i|) : W x = g x := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [q.coord_point] at hd
    have he : w (q.point z) = g (q.point z) := by
      unfold g
      apply eq_sub_of_add_eq
      rcases lt_abs.mp hd with h | h
      · rw [hhi z h.le]
        exact (ha z hz).2 h.le
      · have h' : z q.i ≤ -3/4 := by linarith
        rw [hlo z h',add_zero]
        exact (ha z hz).1 h'
    simp only [W,r,he,sub_self,smul_zero,add_zero]
  have hint : interior (barBox d) ⊆ S := by
    intro z hz
    rcases le_or_gt |z q.i| (3/4) with h | h
    · exact Or.inl h
    right
    apply strain_agree (u := u) hm
    have hp : 3/4 < |q.coord (q.point z) q.i| := by rwa [q.coord_point]
    have ho : IsOpen {x | 3/4 < |q.coord x q.i|} :=
      isOpen_lt continuous_const ((continuous_apply q.i).comp q.smooth_coord.continuous).abs
    filter_upwards [isOpen_interior.mem_nhds (q.point_interior hz),ho.mem_nhds hp] with x hx ht
    exact he x (interior_subset hx) ht
  have hall : barBox d ⊆ S := by
    rw [← barBox_closure]
    exact closure_minimal hint hsc
  refine ⟨r,hr,fun z hz => ?_⟩
  rcases hall (hj.inside hz) with h | h
  · apply strain_agree (u := u) hm
    filter_upwards [hj' z hz h] with x hx
    change w x + ζ x • (g x - w x) = g x
    rw [hx,one_smul,add_sub_cancel]
  · exact h

end Milton.P9
