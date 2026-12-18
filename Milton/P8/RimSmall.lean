import Milton.Common.L2Bound
import Milton.Common.SmoothCutoff
import Milton.P8.Periodize

/-!
# Uniform estimates for copies near the rim

The error per entry is bounded by a scalar function tending to zero.
Constants of this error estimate may depend on the cutoff. The resulting
bound on the full trial field is independent of the cutoff.
-/
noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d}
  {f g : ℝ → X d → ℝ} {A : Field d}

theorem wrap_mem (L : Lattice d) (x : X d) : wrap L x ∈ periodBox L := by
  exact ⟨_,⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩,rfl⟩

theorem periodic_bound {E : Type} [NormedAddCommGroup E] {u : X d → E}
    (hc : Continuous u) (hp : periodic L u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖u x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (periodBox_compact L).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  obtain ⟨n,hn⟩ := wrap_translate L x
  rw [← hp n x, hn]
  exact (hB _ (wrap_mem L x)).trans (le_max_left _ _)

def Small (f : ℝ → X d → ℝ) : Prop := ∃ b : ℝ → ℝ,
  Tendsto b (𝓝[>] 0) (𝓝 0) ∧ ∀ r, 0 < r → ∀ x ∈ openCube d, |f r x| ≤ b r

namespace Small

theorem add (hf : Small f) (hg : Small g) :
    Small (fun r x => f r x + g r x) := by
  obtain ⟨b,hb,hf⟩ := hf
  obtain ⟨c,hc,hg⟩ := hg
  exact ⟨fun r => b r + c r, by simpa using hb.add hc, fun r hr x hx =>
    (abs_add_le _ _).trans (add_le_add (hf r hr x hx) (hg r hr x hx))⟩

theorem sum {I : Type} (s : Finset I) {f : I → ℝ → X d → ℝ}
    (hf : ∀ i ∈ s, Small (f i)) : Small (fun r x => ∑ i ∈ s, f i r x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, tendsto_const_nhds, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem congr {f g : ℝ → X d → ℝ} (hf : Small f)
    (h : ∀ r, 0 < r → ∀ x, g r x = f r x) : Small g := by
  obtain ⟨b,hb,hf⟩ := hf
  exact ⟨b,hb,fun r hr x hx => (h r hr x).symm ▸ hf r hr x hx⟩

theorem half (hf : Small f) : Small (fun r x => f r x / 2) := by
  obtain ⟨b,hb,hf⟩ := hf
  refine ⟨fun r => b r / 2, by simpa using hb.div_const 2, fun r hr x hx => ?_⟩
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (hf r hr x hx) (by norm_num)

theorem product {a : ℝ → ℝ} {v u : X d → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hv : Continuous v) (hu : Continuous u) (hp : periodic L u) :
    Small (fun r x => a r * v x * u (r⁻¹ • x)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedCube d).exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨B,hB,hu⟩ := periodic_bound hu hp
  refine ⟨fun r => |a r| * C * B, by simpa using (ha.abs.mul_const C).mul_const B, ?_⟩
  intro r _ x hx
  have hv := hC _ (openCube_subset d hx)
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs (v x), ← Real.norm_eq_abs (u _)]
  exact (mul_le_mul_of_nonneg_left (hu _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hB)

theorem eventually (hf : Small f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ openCube d, |f r x| ≤ 1 := by
  obtain ⟨b,hb,h⟩ := hf
  filter_upwards [hb.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr hpos x hx
  exact (h r hpos x hx).trans hr.le

end Small

theorem tendsto_scale : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem tendsto_square : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_scale.pow 2)

theorem bounded_matrix {B : ℝ} (hB : 0 ≤ B) (A : V d)
    (he : ∀ i j, |A.val (i,j)| ≤ B) : ‖A‖ ≤ d*B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_entries]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, B^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        sq_le_sq.mpr ((he i j).trans (le_abs_self _))
    _ = _ := by simp; ring

def errorSmall (A : Field d) (ζ : X d → ℝ) (τ : ℝ → Field d) : Prop :=
  ∀ i j, Small (fun r x => entryFn (τ r) i j x - ζ x * entryFn A i j (r⁻¹ • x))

theorem errorSmall.bound {ζ : X d → ℝ} {τ : ℝ → Field d}
    {B : ℝ} (h : errorSmall A ζ τ) (hB : 0 ≤ B) (hb : ∀ x, ‖A x‖ ≤ B)
    (hζ : ∀ x, ζ x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ openCube d, ‖τ r x‖ ≤ d*(B+1) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually]
    with r hr x hx
  apply bounded_matrix (by positivity)
  intro i j
  change |entryFn (τ r) i j x| ≤ _
  have ha : |ζ x * entryFn A i j (r⁻¹ • x)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (hζ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hζ x).2).trans
      ((entry_abs_le _ _ _).trans (hb _))
  have hz := hr i j x hx
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp ha, abs_le.mp hz]))

/-- Exact matches on the chosen compact core. The bound is independent of
the core, while the range of usable scales may depend on it. -/
def Copies (p : Phase) (F : V d) (z : Field d) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ K : Set (X d), IsCompact K → K ⊆ openCube d →
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ y : Field d, localTest p F y ∧ Continuous y ∧
      (∀ x ∈ K, y x = z (r⁻¹ • x)) ∧ ∀ x ∈ openCube d, ‖y x‖ ≤ B

end Milton.P8.Rim
