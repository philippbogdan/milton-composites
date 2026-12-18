import Milton.P9.BranchArea
import Milton.P9.BranchMap
import Milton.Common.SmoothCutoff

/-!
Embedding a transverse motion into all children. A common smooth step
in the axial variable supplies the plateaus between child boxes. The
remaining functions are matched in a neighborhood of each child via
disjoint smooth cutoffs.
-/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {u w : X d → X d} {v x : X d}

structure Motion (i : Fin d) (v : X d) (u : X d → X d) : Prop where
  smooth : ContDiff ℝ ∞ u
  left : ∀ x, x i ≤ -3/4 → u x = 0
  right : ∀ x, 3/4 ≤ x i → u x = v

def workAt (u : X d → X d) (x : X d) := ‖sym (jac u x)‖ ^ 2

theorem work_cont (h : ContDiff ℝ ∞ u) : Continuous (workAt u) :=
  ((P8.symMap d).continuous.comp (continuous_jac (h.of_le (by simp)))).norm.pow 2

theorem work_zero (h : u =ᶠ[𝓝 x] fun _ => v) : workAt u x = 0 := by
  have he : jac u x = 0 := by
    funext j k
    rw [jac,h.fderiv_eq,fderiv_const_apply]
    rfl
  simp [workAt,he,P8.sym_zero]

theorem work_local (a : Child i) (h : ContDiff ℝ ∞ u)
    (he : w =ᶠ[𝓝 x] u ∘ get a) :
    workAt w x = (radius d)⁻¹ ^ 2 * workAt u (get a x) := by
  have hd := ((h.differentiable (by simp) (get a x)).hasFDerivAt.comp x (get_deriv a x)).fderiv
  have hj : jac w x = (radius d)⁻¹ • jac u (get a x) := by
    funext j k
    rw [jac,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,map_smul]
    rfl
  rw [workAt,hj,P8.sym_smul,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (radius_pos d))]
  rfl

def profile (i : Fin d) (v y : X d) : X d :=
  Real.smoothTransition ((2/3) * ((radius d)⁻¹ * y i) + 1/2) • v

def join (i : Fin d) (v : X d) (u : X d → X d) (ζ : X d → ℝ) (x : X d) : X d :=
  profile i v x + ∑ a : Child i, ζ (get a x) • (u (get a x) - profile i v x)

theorem join_smooth (i : Fin d) (v : X d) (h : ContDiff ℝ ∞ u)
    {ζ : X d → ℝ} (hz : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (join i v u ζ) := by
  have hg : ContDiff ℝ ∞ (profile i v) := by
    let f (y : X d) : ℝ := (2/3) * ((radius d)⁻¹ * y i) + 1/2
    have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
    exact (Real.smoothTransition.contDiff.comp hf).smul (contDiff_const (c := v))
  exact hg.add (ContDiff.sum fun a _ =>
    (hz.comp (smooth_get a)).smul ((h.comp (smooth_get a)).sub hg))

theorem join_left (h : Motion i v u) (ζ : X d → ℝ)
    (hx : x i ≤ -3/4 * radius d) : join i v u ζ x = 0 := by
  have hx' := (inv_mul_le_iff₀ (radius_pos d)).mpr
    (show x i ≤ radius d * (-3/4) from hx.trans_eq (mul_comm _ _))
  have hg : profile i v x = 0 := by
    rw [profile,Real.smoothTransition.zero_of_nonpos (by linarith only [hx']),zero_smul]
  have hu (a : Child i) : u (get a x) = 0 := h.left _ (by rw [get_axial]; exact hx')
  simp [join,hg,hu]

theorem join_right (h : Motion i v u) (ζ : X d → ℝ)
    (hx : 3/4 * radius d ≤ x i) : join i v u ζ x = v := by
  have hx' := (le_inv_mul_iff₀ (radius_pos d)).mpr
    (show radius d * (3/4) ≤ x i from (mul_comm _ _).trans_le hx)
  have hg : profile i v x = v := by
    rw [profile,Real.smoothTransition.one_of_one_le (by linarith only [hx']),one_smul]
  have hu (a : Child i) : u (get a x) = v := h.right _ (by rw [get_axial]; exact hx')
  simp [join,hg,hu]

theorem join_motion (h : Motion i v u) {ζ : X d → ℝ} (hz : ContDiff ℝ ∞ ζ) :
    Motion i v (join i v u ζ) :=
  ⟨join_smooth i v h.smooth hz,
    fun _ hx => join_left h ζ (by linarith only [hx,radius_lt d]),
    fun _ hx => join_right h ζ (by linarith only [hx,radius_lt d])⟩

theorem join_plateau (h : Motion i v u) (ζ : X d → ℝ) (hx : radius d ≤ |x i|) :
    workAt (join i v u ζ) x = 0 := by
  rcases le_abs.mp hx with hr|hl
  · have h' : 3/4 * radius d < x i := by linarith only [hr,radius_pos d]
    apply work_zero (v := v)
    filter_upwards [((continuous_apply i).tendsto x).eventually_const_lt h'] with y hy
    exact join_right h ζ hy.le
  · have h' : x i < -3/4 * radius d := by linarith only [hl,radius_pos d]
    apply work_zero (v := 0)
    filter_upwards [((continuous_apply i).tendsto x).eventually_lt_const h'] with y hy
    exact join_left h ζ hy.le

def wide (d : ℕ) := {y : X d | ∀ j, |y j| < widen d}

theorem wide_cutoff (d : ℕ) : ∃ ζ : X d → ℝ, ContDiff ℝ ∞ ζ ∧
    tsupport ζ ⊆ wide d ∧ ∀ x ∈ barBox d, ζ =ᶠ[𝓝 x] (fun _ => 1) := by
  have ho : IsOpen (wide d) := by
    rw [wide,ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).abs continuous_const
  have hsub : barBox d ⊆ wide d :=
    fun _ hx j => (in_box_iff.mp hx j).trans_lt (widen_lt d)
  obtain ⟨ζ,hs,_,ht,_,he⟩ := smooth_cutoff (show IsCompact (barBox d) from isCompact_Icc) ho hsub
  exact ⟨ζ,hs,ht,he⟩

theorem join_near (v : X d) (u : X d → X d) {ζ : X d → ℝ} (hz : tsupport ζ ⊆ wide d)
    (he : ∀ y ∈ barBox d, ζ =ᶠ[𝓝 y] (fun _ => 1))
    (a : Child i) (hx : x ∈ box a) : join i v u ζ =ᶠ[𝓝 x] u ∘ get a := by
  classical
  have hz' : ∀ᶠ y in 𝓝 x, ∀ b : Child i, b ≠ a → ζ (get b y) = 0 := by
    apply eventually_all.mpr
    intro b
    by_cases hb : b = a
    · exact Eventually.of_forall fun y hn => (hn hb).elim
    obtain ⟨k,_,hk⟩ := separate hb hx
    have ht : get b x ∉ tsupport ζ := fun ht => hk.not_ge (hz ht k).le
    have he' := notMem_tsupport_iff_eventuallyEq.mp ht
    filter_upwards [((smooth_get b).continuous.tendsto x).eventually he'] with y hy
    exact fun _ => hy
  filter_upwards [hz',((smooth_get a).continuous.tendsto x).eventually
    (he _ ((in_child a).mp hx))] with y hy hya
  rw [join,Finset.sum_eq_single a]
  · rw [hya,one_smul,add_sub_cancel,Function.comp_apply]
  · intro b _ hb
    rw [hy b hb,zero_smul]
  · simp

/-- A single smooth displacement agrees locally with the child motions.
The extra bending occurs away from the fixed occupied set. -/
theorem extend_motion (h : Motion i v u) :
    ∃ w, Motion i v w ∧ (∀ x, radius d ≤ |x i| → workAt w x = 0) ∧
      ∀ (a : Child i) y, y ∈ barBox d →
        workAt w (put a y) = (radius d)⁻¹ ^ 2 * workAt u y := by
  obtain ⟨ζ,hζ,ht,he⟩ := wide_cutoff d
  refine ⟨_,join_motion h hζ,fun x hx => join_plateau h ζ hx,fun a y hy => ?_⟩
  rw [work_local a h.smooth (join_near v u ht he a ⟨y,hy,rfl⟩),get_put]

end Milton.P9.Branch
