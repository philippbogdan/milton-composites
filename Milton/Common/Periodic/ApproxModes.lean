import Milton.Common.Periodic.Shift
import Milton.Common.Periodic.Character

/-! A common closure argument for two changes of frequency. In a large
dilation one may add a fixed sideband to each character. A single integral
change of variables can also approximate any reciprocal lattice. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Filter UnitAddTorus
open scoped Topology

variable {d : ℕ} {σ : Sign} {F : V d} {u v : ℕ → Wave d}

def UniformModes (σ : Sign) (u : ℕ → Wave d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ v ∈ modes (cube d) σ, ∀ x, ‖u n x - v x‖ ≤ ε

theorem UniformModes.zero (d : ℕ) (σ : Sign) :
    UniformModes σ (0 : ℕ → Wave d) := by
  intro ε hε
  exact Eventually.of_forall fun _ =>
    ⟨0, (modes _ _).zero_mem, fun _ => by simpa using hε.le⟩

theorem UniformModes.add (hu : UniformModes σ u) (hv : UniformModes σ v) :
    UniformModes σ (u+v) := by
  intro ε hε
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)] with n hn hn'
  obtain ⟨a,ha,he⟩ := hn
  obtain ⟨b,hb,he'⟩ := hn'
  refine ⟨a+b,(modes _ _).add_mem ha hb,fun x => ?_⟩
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (he x) (he' x)).trans_eq (add_halves ε))

theorem UniformModes.smul (hu : UniformModes σ u) (r : ℝ) :
    UniformModes σ (r • u) := by
  by_cases hr : r = 0
  · rw [hr, zero_smul]
    exact UniformModes.zero _ _
  intro ε hε
  have hp := norm_pos_iff.mpr hr
  filter_upwards [hu _ (div_pos hε hp)] with n hn
  obtain ⟨a,ha,he⟩ := hn
  refine ⟨r • a,(modes _ _).smul_mem r ha,fun x => ?_⟩
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, mul_comm ‖r‖]
  exact (le_div_iff₀ hp).mp (he x)

theorem frequency_ne_zero (K : Lattice d) {k : Frequency d} (hk : k ≠ 0) :
    frequency K k ≠ 0 := by
  intro h
  have he := K.injective (h.trans (map_zero K).symm)
  apply hk
  funext i
  have hi : (k i:ℝ) = 0 := congrFun he i
  exact_mod_cast hi

theorem norm_mode_le (k : Frequency d) (b : Bool) (x : T d) : ‖mode k b x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (((mFourier k).norm_coe_le_norm x).trans_eq mFourier_norm)
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem uniform_shift {ν : X d} (hν : ν ≠ 0) {k : ℕ → Frequency d}
    (hk : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • frequency (cube d) (k n)) atTop (𝓝 ν))
    (hs : symbol σ ν F) (b : Bool) :
    UniformModes σ (fun n x => mode (k n) b x • F) := by
  obtain ⟨G,hG,hg⟩ := symbol_tendsto hν hk hs
  intro ε hε
  filter_upwards [hk.eventually_ne hν, eventually_gt_atTop (0:ℕ), hg,
    (Metric.tendsto_nhds.mp hG) ε hε] with n hn hn' hs' he
  have hkn : k n ≠ 0 := by
    intro h
    apply hn
    rw [h, show frequency (cube d) (0 : Frequency d) = 0 by simp [frequency]; rfl, smul_zero]
  rw [symbol_smul_iff (by positivity : (n:ℝ)⁻¹ ≠ 0)] at hs'
  refine ⟨_,mem_modes_single hkn hs' b, fun x => ?_⟩
  rw [← smul_sub, norm_smul, norm_sub_rev, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (norm_mode_le _ _ _)).trans he.le

theorem tendsto_sideband (k l : Frequency d) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • frequency (cube d) (n • k + l)) atTop
      (𝓝 (frequency (cube d) k)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have ht := (tendsto_const_nhds (x := frequency (cube d) k)).add
    (hi.smul (tendsto_const_nhds (x := frequency (cube d) l)))
  rw [zero_smul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  funext i
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp [frequency,cube,nsmul_eq_mul,mul_add,hn']

theorem uniform_modulated {k : Frequency d} (hk : k ≠ 0)
    (hs : symbol σ (frequency (cube d) k) F) (b : Bool) (l : Frequency d) (c : Bool) :
    UniformModes σ (fun n x => mode l c x • (mode k b (n • x) • F)) := by
  have hν := frequency_ne_zero (cube d) hk
  have hp := uniform_shift hν (tendsto_sideband k l) hs (xor b c)
  have hm := uniform_shift hν (tendsto_sideband k (-l)) hs (xor b c)
  let a : ℝ := if b && c then (-1:ℝ)/2 else 1/2
  let e : ℝ := if !b && c then (-1:ℝ)/2 else 1/2
  convert (hp.smul a).add (hm.smul e) using 1
  funext n x
  rw [mode_dilate, smul_smul, mul_comm, mode_mul, add_smul, mul_smul, mul_smul,
    sub_eq_add_neg]
  rfl

end Milton.Bounds
