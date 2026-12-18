import Milton.Common.Periodic.ApproxModes
import Milton.Common.Rounding

/-! Pulling a torus field back by an integer covering acts on all its
characters by the same matrix. The transpose in the spatial map is
essential. The real matrix may have either sign of determinant. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Filter Matrix
open scoped Topology

variable {d : ℕ} {σ : Sign} {K : Lattice d} {z : Wave d} {F : V d}

def torusCover (R : Matrix (Fin d) (Fin d) ℤ) (x : T d) : T d :=
  fun i => ∑ j, R j i • x j

theorem continuous_torusCover (R : Matrix (Fin d) (Fin d) ℤ) :
    Continuous (torusCover R) :=
  continuous_pi fun i => continuous_dotCircle (fun j => R j i)

theorem mp_torusCover {R : Matrix (Fin d) (Fin d) ℤ}
    (hu : IsUnit (R.map (fun a : ℤ => (a : ℝ)))) :
    MeasurePreserving (torusCover R) volume volume := by
  let φ : T d →+ T d :=
    { toFun := torusCover R
      map_zero' := by ext i; simp [torusCover]
      map_add' := by intro x y; ext i; simp [torusCover, smul_add, Finset.sum_add_distrib] }
  refine mp_compact_surjective φ (continuous_torusCover R) ?_
  intro y
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have hq : Function.Surjective q :=
    QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1:ℝ))
  choose b hb using fun i => hq (y i)
  obtain ⟨a,ha⟩ := mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_transpose _).mpr hu) b
  refine ⟨fun i => q (a i), ?_⟩
  funext i
  change (∑ j, R j i • q (a j)) = y i
  rw [← hb i, ← ha]
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, ← zsmul_eq_mul,
    map_sum, map_zsmul]

theorem dot_torusCover (R : Matrix (Fin d) (Fin d) ℤ) (k : Frequency d) (x : T d) :
    dotCircle k (torusCover R x) = dotCircle (R *ᵥ k) x := by
  simp only [dotCircle, torusCover, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul,
    ← mul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem mode_torusCover (R : Matrix (Fin d) (Fin d) ℤ) (k : Frequency d)
    (b : Bool) (x : T d) :
    mode k b (torusCover R x) = mode (R *ᵥ k) b x := by
  simp only [mode,character_dot,dot_torusCover]

variable {R : ℕ → Matrix (Fin d) (Fin d) ℤ}

theorem uniform_torusCover (hz : z ∈ modes K σ)
    (hR : ∀ k : Frequency d, Tendsto (fun n : ℕ =>
      (n:ℝ)⁻¹ • frequency (cube d) (R n *ᵥ k)) atTop (𝓝 (frequency K k))) :
    UniformModes σ (fun n x => z (torusCover (R n) x)) := by
  apply modes_induction (P := fun v => UniformModes σ
    (fun n x => v (torusCover (R n) x))) hz
  · intro k b F hk hs
    simp_rw [mode_torusCover]
    exact uniform_shift (frequency_ne_zero K hk) (hR k) hs b
  · exact UniformModes.zero _ _
  · exact fun _ _ _ _ h₁ h₂ => h₁.add h₂
  · exact fun r _ _ h₁ => h₁.smul r

theorem trial_torusCover (hz : trial K σ F z)
    (hR : ∀ k : Frequency d, Tendsto (fun n : ℕ =>
      (n:ℝ)⁻¹ • frequency (cube d) (R n *ᵥ k)) atTop (𝓝 (frequency K k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ v, trial (cube d) σ F v ∧
      ∀ x, ‖z (torusCover (R n) x) - v x‖ ≤ ε := by
  filter_upwards [uniform_torusCover (trial_iff.mp hz) hR ε hε] with n hn
  obtain ⟨w,hw,he⟩ := hn
  refine ⟨(fun _ => F) + w, ?_, fun x => ?_⟩
  · simpa only [add_zero] using (trial_const (cube d) σ F).add (trial_zero_iff.mpr hw)
  · rw [Pi.add_apply, ← sub_sub]
    exact he x

end Milton.Bounds
