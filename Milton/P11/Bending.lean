import Milton.P11.Weight

/-! A smooth test displacement on a tilted contact. The block rotates
while the overall load is a dilation. On the inner side of a face the
one-dimensional transition is constant and leaves the block unchanged. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

def whirl (b : ℝ) := Real.sqrt 3 / (3*b^2)
def amp (b : ℝ) := -2/(3*b^2)

def blockField (b : ℝ) (z : X 2) : X 2 :=
  ![-z 0 - whirl b * z 1, -z 1 + whirl b * z 0]

@[fun_prop] theorem blockField_smooth (b : ℝ) : ContDiff ℝ ∞ (blockField b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [blockField] <;> fun_prop

theorem block_across {b : ℝ} (hb : Small b) (e : Face) (z : X 2) :
    blockField b (z - across e) =
      blockField b z + dir e.2 • (amp b • R (b^2) e.1) := by
  have := hb.pos
  funext i
  fin_cases i
  · simp [blockField,whirl,across,amp,normal,R]
    field_simp
    ring_nf
    rw [sqrt3_sq]
    ring
  · simp [blockField,whirl,across,amp,normal,R]
    field_simp
    ring

def ramp (b t : ℝ) := Real.smoothTransition ((t+b)/(2*b))

theorem ramp_smooth (b : ℝ) : ContDiff ℝ ∞ (ramp b) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

def twist (b : ℝ) (h : ℝ → ℝ) (e : Face) (z : X 2) :=
  let a := axisCoord (b^2) e z
  let q := h (crossCoord (b^2) e z)
  (ramp b a + (dir e.2 - 1)/2) +
    (1/6)*(q*q)*deriv (deriv (ramp b)) a

def transverse (b : ℝ) (h : ℝ → ℝ) (e : Face) (z : X 2) :=
  h (crossCoord (b^2) e z) * deriv (ramp b) (axisCoord (b^2) e z)

def bend (b : ℝ) (h : ℝ → ℝ) (e : Face) (z : X 2) : X 2 :=
  blockField b z + amp b • (twist b h e z • R (b^2) e.1 -
    transverse b h e z • B (b^2) e.1)

theorem twist_smooth (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (e : Face) :
    ContDiff ℝ ∞ (twist b h e) :=
  (((ramp_smooth b).comp (axis_smooth _ e)).add contDiff_const).add
    ((contDiff_const.mul ((hh.comp (cross_smooth _ e)).mul
      (hh.comp (cross_smooth _ e)))).mul
        ((smooth_deriv (smooth_deriv (ramp_smooth b))).comp (axis_smooth _ e)))

theorem transverse_smooth (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (e : Face) :
    ContDiff ℝ ∞ (transverse b h e) :=
  (hh.comp (cross_smooth _ e)).mul ((smooth_deriv (ramp_smooth b)).comp (axis_smooth _ e))

theorem bend_smooth (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (e : Face) :
    ContDiff ℝ ∞ (bend b h e) :=
  by
    have hr : ContDiff ℝ ∞ (fun _ : X 2 => R (b^2) e.1) := contDiff_const
    have hB : ContDiff ℝ ∞ (fun _ : X 2 => B (b^2) e.1) := contDiff_const
    have ha : ContDiff ℝ ∞ (fun _ : X 2 => amp b) := contDiff_const
    exact (blockField_smooth b).add (ha.smul (((twist_smooth b hh e).smul hr).sub
      ((transverse_smooth b hh e).smul hB)))

variable {b C : ℝ} {z : X 2} {e f : Face}

theorem bend_match (hb : Small b) (h : ℝ → ℝ) : Match (bend b h) := by
  intro e z
  funext i
  simp only [bend,twist,transverse,crossCoord,axisCoord,along_across,offset_across,
    block_across hb,Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [flipFace,dir_flip]
  ring

private theorem ramp_plateau (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z)
    (hs : distFace e z ≤ -3*b) :
    ∃ k : ℝ, (ramp b =ᶠ[𝓝 (axisCoord (b^2) e z)] fun _ => k) ∧
      k + (dir e.2 - 1)/2 = 0 := by
  have hp : 0 < 2*b := by linarith [hb.pos]
  rcases axis_plateau hb hz he hs with ⟨hd,hl⟩ | ⟨hd,hr⟩
  · refine ⟨0,?_,by rw [hd]; ring⟩
    filter_upwards [gt_mem_nhds hl] with x hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hp.le)
  · refine ⟨1,?_,by rw [hd]; ring⟩
    filter_upwards [lt_mem_nhds hr] with x hx
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith))

private theorem bend_plateau (hb : Small b) (hz : z ∈ hex) (he : Near 9 b e z)
    (hs : distFace e z ≤ -3*b) (h : ℝ → ℝ) :
    bend b h e =ᶠ[𝓝 z] blockField b := by
  obtain ⟨k,hk,hk'⟩ := ramp_plateau hb hz he hs
  have hd : deriv (ramp b) =ᶠ[𝓝 (axisCoord (b^2) e z)] fun _ => 0 := by
    filter_upwards [hk.deriv] with y hy
    rw [hy,deriv_const]
  have hd' : deriv (deriv (ramp b)) =ᶠ[𝓝 (axisCoord (b^2) e z)] fun _ => 0 := by
    filter_upwards [hd.deriv] with y hy
    rw [hy,deriv_const]
  have ha := (axis_cont (b^2) e).tendsto z
  filter_upwards [ha.eventually hk,ha.eventually hd,ha.eventually hd'] with x hx hx' hx''
  simp [bend,twist,transverse,hx,hx',hx'',hk']

/-- A smooth mask on the tangential coordinate, vanishing near the vertices. -/
def gate (b t : ℝ) := Real.smoothTransition ((1-50*b-t)/(10*b)) *
  Real.smoothTransition ((1-50*b+t)/(10*b))

theorem gate_smooth (b : ℝ) : ContDiff ℝ ∞ (gate b) := by
  unfold gate
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem gate_one (hb : Small b) {t : ℝ} (ht : |t| < 1-60*b) : gate b t = 1 := by
  have hp : 0 < 10*b := by linarith [hb.pos]
  rw [gate,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr
    (by linarith [abs_lt.mp ht])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr
      (by linarith [abs_lt.mp ht])),one_mul]

theorem gate_zero (hb : Small b) {t : ℝ} (ht : 1-50*b < |t|) : gate b t = 0 := by
  have hp : 0 ≤ 10*b := by linarith [hb.pos]
  unfold gate
  rcases lt_abs.mp ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hp),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show (1-50*b+t)/(10*b) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hp),mul_zero]

def faceField (b : ℝ) (h : ℝ → ℝ) (e : Face) (z : X 2) :=
  gate b (along e z) • bend b h e z

theorem faceField_smooth (b : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (e : Face) :
    ContDiff ℝ ∞ (faceField b h e) :=
  ((gate_smooth b).comp (along_smooth e)).smul (bend_smooth b hh e)

theorem faceField_match (hb : Small b) (h : ℝ → ℝ) : Match (faceField b h) := by
  intro e z
  rw [faceField,faceField,along_across,bend_match hb h e z]

theorem faceField_inner (hb : Small b) (h : ℝ → ℝ) (ht : |along e z| < 1-90*b) :
    faceField b h e =ᶠ[𝓝 z] bend b h e := by
  have ht' : |along e z| < 1-60*b := by linarith [hb.pos]
  filter_upwards [((along_cont e).abs.tendsto z).eventually (gt_mem_nhds ht')] with x hx
  simp [faceField,gate_one hb hx]

theorem faceField_zero (hb : Small b) (h : ℝ → ℝ) (ht : 1-50*b < |along e z|) :
    faceField b h e =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [((along_cont e).abs.tendsto z).eventually (lt_mem_nhds ht)] with x hx
  simp [faceField,gate_zero hb hx]

theorem faceField_agree (hb : Small b) (h : ℝ → ℝ) : Agree 4 b (faceField b h) := by
  intro z hz e f he hf
  by_cases eq : e = f
  · exact eq ▸ EventuallyEq.rfl
  have he' : Near 9 b e z := he.mono hb (by norm_num)
  have hf' : Near 9 b f z := hf.mono hb (by norm_num)
  exact (faceField_zero hb h (corner_outside hb hz eq he' hf')).trans
    (faceField_zero hb h (corner_outside hb hz (Ne.symm eq) hf' he')).symm

def innerDisp (b : ℝ) (h : ℝ → ℝ) :=
  blend 4 b (faceField b h) (blockField b)

theorem innerDisp_fits (hb : Small b) (h : ℝ → ℝ) : Fits (innerDisp b h) :=
  blend_fits hb (by norm_num) (faceField_agree hb h) (faceField_match hb h) _

def disp (p : RodData b C) (n : ℕ) := extend (innerDisp b (p.h n))

theorem disp_periodic (p : RodData b C) (n : ℕ) : periodic tri (disp p n) :=
  (innerDisp_fits p.small (p.h n)).periodic

theorem disp_smooth (p : RodData b C) (n : ℕ) : ContDiff ℝ ∞ (disp p n) :=
  (innerDisp_fits p.small (p.h n)).smooth
    (blend_smooth (faceField_smooth b (p.hs n)) (blockField_smooth b) _ _)

/-- Germs, including the full transition strip of the face mask. -/
theorem disp_local (p : RodData b C) (n : ℕ) (hz : z ∈ hex) (hs : Safe b p.S z) :
    (disp p n =ᶠ[𝓝 z] blockField b) ∨
    ∃ e, crossCoord (b^2) e z ∈ p.S ∧ (disp p n =ᶠ[𝓝 z] bend b (p.h n) e) := by
  have hb := p.small
  have h := (innerDisp_fits hb (p.h n)).germ hz
  by_cases hn : ∃ e, Near 4 b e z
  · obtain ⟨e,he⟩ := hn
    have h9 : Near 9 b e z := he.mono hb (by norm_num)
    obtain ⟨ht,hr⟩ := hs e he
    have hi := faceField_inner hb (p.h n) ht
    by_cases hd : Deep 4 b e z
    · exact Or.inr ⟨e,hr,h.trans ((blend_face hb (faceField_agree hb (p.h n))
        (blockField b) hz hd).trans hi)⟩
    · have hk : distFace e z ≤ -3*b := by unfold Deep at hd; linarith
      refine Or.inl (h.trans (interpolate_eq hb ?_ _ (Or.inl EventuallyEq.rfl)))
      intro f hf
      have hf' : Near 9 b f z := hf.mono hb (by norm_num)
      rw [← unique_face hb hz h9 ht hf']
      exact hi.trans (bend_plateau hb hz h9 hk _)
  · exact Or.inl (h.trans (blend_inner hb (not_exists.mp hn) _ _))

end Milton.P11
