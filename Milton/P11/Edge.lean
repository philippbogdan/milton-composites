import Milton.P11.Blend
import Milton.P11.Ideal

/-! Face Airy corrections in tilted coordinates. At a corner the two
adjacent formulas agree as polynomials throughout a neighborhood. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

def localQuad (ε : ℝ) (e : Face) (z : X 2) :=
  -(ca e.1 - 3*ε*da e.1) * (offset e z)^2 / 2 +
    (ca e.1 - 3*ε*da e.1) * (along e z)^2 / 6 -
    (da e.1 + ε*ca e.1) * offset e z * along e z

def edgeG (ε : ℝ) (g : ℝ → ℝ) (e : Face) (z : X 2) :=
  ca e.1 * g (crossCoord ε e z) - ε * da e.1 / 2 - localQuad ε e z

theorem edgeG_zero (e : Face) : edgeG 0 quartic e = baseEdge e := by
  funext z
  simp [edgeG,crossCoord,localQuad,baseEdge]

@[fun_prop] theorem localQuad_smooth (ε : ℝ) (e : Face) : ContDiff ℝ ∞ (localQuad ε e) := by
  unfold localQuad
  fun_prop

theorem edgeG_smooth (ε : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (e : Face) :
    ContDiff ℝ ∞ (edgeG ε g e) :=
  ((contDiff_const.mul (hg.comp (cross_smooth ε e))).sub contDiff_const).sub
    (localQuad_smooth ε e)

theorem edgeG_match (ε : ℝ) (g : ℝ → ℝ) : Match (edgeG ε g) := by
  intro e z
  simp only [edgeG,localQuad,crossCoord,along_across,offset_across]
  rfl

def cornerTrace (e f : Face) (r : ℝ) := 1/6 + (2/3)*(cornerSign e f.1 * r - 1)

set_option maxHeartbeats 1400000 in
theorem corner_identity (ε : ℝ) (e f : Face)
    (hi : e.1 ≠ f.1) (hd : dir f.2 = -dir e.2) (z : X 2) :
    edgeG ε (cornerTrace e f) e z = edgeG ε (cornerTrace f e) f z := by
  simp only [edgeG,localQuad,crossCoord,along,offset,cornerTrace,cornerSign,hd]
  rcases dir_cases e.2 with h|h <;> rw [h] <;>
    generalize e.1 = i, f.1 = j at hi ⊢ <;>
    fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim |
      (norm_num [ca,da,u,v]; ring)

variable {b C : ℝ} {z : X 2} {e f : Face}

theorem corner_formula (p : RodData b C) (n : ℕ) (hz : z ∈ hex)
    (h : e ≠ f) (he : Near 9 b e z) (hf : Near 9 b f z) :
    edgeG (b^2) (p.g n) e =ᶠ[𝓝 z] edgeG (b^2) (cornerTrace e f) e := by
  have hc := abs_lt.mp (corner_cross p.small hz h he hf)
  have hs := (cross_cont (b^2) e).tendsto z
  rcases corner_sign e f.1 with ha|ha
  · have hh : 1-100*b < crossCoord (b^2) e z := by linarith
    filter_upwards [hs.eventually (lt_mem_nhds hh)] with y hy
    simp only [edgeG,cornerTrace,ha,one_mul, p.right n _ hy.le]
  · have hh : crossCoord (b^2) e z < -1+100*b := by linarith
    filter_upwards [hs.eventually (gt_mem_nhds hh)] with y hy
    simp only [edgeG,cornerTrace,ha, p.left n _ hy.le]
    ring

theorem edgeG_agree (p : RodData b C) (n : ℕ) : Agree 9 b (edgeG (b^2) (p.g n)) := by
  intro z hz e f he hf
  by_cases h : e = f
  · exact h ▸ EventuallyEq.rfl
  obtain ⟨hi,hd⟩ := corner_faces p.small hz h he hf
  have hh : edgeG (b^2) (cornerTrace e f) e =ᶠ[𝓝 z] edgeG (b^2) (cornerTrace f e) f :=
    Eventually.of_forall (corner_identity (b^2) e f hi hd)
  exact (corner_formula p n hz h he hf).trans
    (hh.trans
      (corner_formula p n hz (Ne.symm h) hf he).symm)

def insideG (p : RodData b C) (f : X 2 → ℝ) (n : ℕ) :=
  blend 9 b (edgeG (b^2) (p.g n)) f

theorem insideG_fits (p : RodData b C) (f : X 2 → ℝ) (n : ℕ) : Fits (insideG p f n) :=
  blend_fits p.small (by norm_num) (edgeG_agree p n) (edgeG_match _ _) f

theorem insideG_smooth (p : RodData b C) {f : X 2 → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (insideG p f n) :=
  blend_smooth (edgeG_smooth _ (p.gs n)) hf _ _

end Milton.P11
