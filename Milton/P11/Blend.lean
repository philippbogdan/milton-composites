import Milton.P11.Jet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth interpolation from one interior field into six compatible
face formulas. The two types of field can use different strip widths. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

theorem turn_hex_iff (z : X 2) : turn z ∈ hex ↔ z ∈ hex := by
  refine ⟨fun h => ?_,hex_turn⟩
  simpa [turn_twice] using hex_turn (hex_turn h)

theorem hex_frame (i : Axis) (z : X 2) : z ∈ hex ↔ |u i z| ≤ 1 ∧ |u i z|+|v i z| ≤ 2 := by
  have h0 (x : X 2) : x ∈ hex ↔ |u 0 x| ≤ 1 ∧ |u 0 x|+|v 0 x| ≤ 2 := by
    simp [hex,u,v,horiz,vert,ca,da]
  fin_cases i
  · exact h0 z
  · have h : turn (turn z) ∈ hex ↔ |u (1+1+1) (turn (turn z))| ≤ 1 ∧
        |u (1+1+1) (turn (turn z))|+|v (1+1+1) (turn (turn z))| ≤ 2 := h0 _
    rw [turn_hex_iff, turn_hex_iff, u_cycle, u_cycle, v_cycle, v_cycle] at h
    exact h
  · have h : turn z ∈ hex ↔ |u (2+1) (turn z)| ≤ 1 ∧
        |u (2+1) (turn z)|+|v (2+1) (turn z)| ≤ 2 := h0 _
    rw [turn_hex_iff, u_cycle, v_cycle] at h
    exact h

theorem across_hex (e : Face) {z : X 2} (hz : z ∈ hex) (h : distFace e z = 0) :
    z - across e ∈ hex := by
  have ho : offset e z = 0 := abs_eq_zero.mp ((abs_offset hz e).trans (by rw [h,neg_zero]))
  have hoff := (offset_across e z).trans ho
  have h₁ : u e.1 (z - across e) = -u e.1 z := by
    simp only [offset,flipFace,dir_flip] at hoff ho
    linarith
  have h₂ : v e.1 (z - across e) = v e.1 z := along_across e z
  rw [hex_frame e.1, h₁, h₂, abs_neg]
  exact (hex_frame e.1 z).mp hz

def fade (w b : ℝ) (e : Face) (z : X 2) : ℝ :=
  Real.smoothTransition ((distFace e z + w*b)/b)

def Deep (w b : ℝ) (e : Face) (z : X 2) := -(w-1)*b < distFace e z

theorem Deep.near {w b : ℝ} {e : Face} {z : X 2} (h : Deep w b e z) (hb : Small b) :
    Near w b e z := by
  unfold Deep at h
  unfold Near
  linarith [hb.pos]

@[fun_prop] theorem fade_smooth (w b : ℝ) (e : Face) : ContDiff ℝ ∞ (fade w b e) :=
  Real.smoothTransition.contDiff.comp (((distFace_smooth e).add contDiff_const).div_const b)

theorem fade_zero {w b : ℝ} {e : Face} {z : X 2} (hb : Small b) (h : ¬ Near w b e z) :
    ∀ᶠ x in 𝓝 z, fade w b e x = 0 := by
  unfold Near at h
  filter_upwards [((distFace_cont e).tendsto z).eventually (gt_mem_nhds (lt_of_not_ge h))]
    with x hx
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hb.pos.le)

theorem fade_one {w b : ℝ} {e : Face} {z : X 2} (hb : Small b) (h : Deep w b e z) :
    ∀ᶠ x in 𝓝 z, fade w b e x = 1 := by
  filter_upwards [((distFace_cont e).tendsto z).eventually (lt_mem_nhds h)] with x hx
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb.pos).mpr (by linarith))

section Pasting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def interpolate (w b : ℝ) (g : Face → X 2 → E) (f : X 2 → E) :
    List Face → X 2 → E
  | [] => f
  | e::l => fun x => interpolate w b g f l x +
      fade w b e x • (g e x - interpolate w b g f l x)

def blend (w b : ℝ) (g : Face → X 2 → E) (f : X 2 → E) : X 2 → E :=
  interpolate w b g f Finset.univ.toList

variable {w b : ℝ} {g : Face → X 2 → E} {f H : X 2 → E} {z : X 2}

theorem interpolate_smooth (hg : ∀ e, ContDiff ℝ ∞ (g e)) (hf : ContDiff ℝ ∞ f)
    (w b : ℝ) (l : List Face) : ContDiff ℝ ∞ (interpolate w b g f l) := by
  induction l with
  | nil => exact hf
  | cons e l ih =>
    rw [interpolate]
    exact ih.add ((fade_smooth _ _ _).smul ((hg e).sub ih))

theorem blend_smooth (hg : ∀ e, ContDiff ℝ ∞ (g e)) (hf : ContDiff ℝ ∞ f) (w b : ℝ) :
    ContDiff ℝ ∞ (blend w b g f) := interpolate_smooth hg hf _ _ _

theorem interpolate_eq (hb : Small b) (hg : ∀ e, Near w b e z → g e =ᶠ[𝓝 z] H)
    (l : List Face) (hf : f =ᶠ[𝓝 z] H ∨ ∃ e ∈ l, Deep w b e z) :
    interpolate w b g f l =ᶠ[𝓝 z] H := by
  induction l with
  | nil => simpa [interpolate] using hf
  | cons e l ih =>
    by_cases he : Deep w b e z
    · filter_upwards [fade_one hb he,hg e (he.near hb)] with x hx hx'
      simp [interpolate, hx, hx']
    have hr : f =ᶠ[𝓝 z] H ∨ ∃ e' ∈ l, Deep w b e' z := by
      rcases hf with hf|⟨e',hm,hh⟩
      · exact Or.inl hf
      refine Or.inr ⟨e',?_,hh⟩
      exact (List.mem_cons.mp hm).resolve_left (by rintro rfl; exact he hh)
    by_cases hn : Near w b e z
    · filter_upwards [ih hr, hg e hn] with x hx hx'
      simp [interpolate, hx, hx']
    · filter_upwards [ih hr, fade_zero hb hn] with x hx hx'
      simp [interpolate, hx, hx']

def Agree (w b : ℝ) (g : Face → X 2 → E) : Prop :=
  ∀ z ∈ hex, ∀ e e', Near w b e z → Near w b e' z → g e =ᶠ[𝓝 z] g e'

def Match (g : Face → X 2 → E) : Prop :=
  ∀ e z, g e z = g (flipFace e) (z - across e)

theorem blend_face (hb : Small b) (hag : Agree w b g) (f : X 2 → E) (hz : z ∈ hex)
    {e : Face} (hd : Deep w b e z) : blend w b g f =ᶠ[𝓝 z] g e :=
  interpolate_eq hb (fun k hk => hag z hz k e hk (hd.near hb)) _
    (Or.inr ⟨e,by simp,hd⟩)

theorem blend_inner (hb : Small b) (hw : ∀ e, ¬ Near w b e z)
    (f : X 2 → E) (g : Face → X 2 → E) : blend w b g f =ᶠ[𝓝 z] f :=
  interpolate_eq hb (fun k hk => (hw k hk).elim) _ (Or.inl EventuallyEq.rfl)

theorem blend_fits (hb : Small b) (hw : 1 < w) (hag : Agree w b g) (hm : Match g)
    (f : X 2 → E) : Fits (blend w b g f) := by
  intro e z hz he
  have h : -(w-1)*b < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hw)) hb.pos
  have h₁ : Deep w b e z := by unfold Deep; rwa [he]
  have h₂ : Deep w b (flipFace e) (z - across e) := by
    unfold Deep
    rwa [distFace_across,he,neg_zero]
  have ht : Continuous (fun x : X 2 => x - across e) := by fun_prop
  filter_upwards [blend_face hb hag f hz h₁,
    (ht.tendsto z).eventually (blend_face hb hag f (across_hex e hz he) h₂)] with x h₃ h₄
  exact h₃.trans ((hm e x).trans h₄.symm)

end Pasting
end Milton.P11
