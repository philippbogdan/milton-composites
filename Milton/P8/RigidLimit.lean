import Milton.P8.RigidChords
import Milton.P8.ClosedStrain
import Milton.Common.Periodic.Everywhere

/-!
Convergence of smooth strains and localization of their zero sets
suffice for the contact argument. Korn's inequality controls each
directional derivative. Centering the corrections gives convergence
of their displacements after extraction.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

variable {d : ℕ} {c : Cell d} {w v : X d → X d} {G : X d → Array₂ d}
variable {F : Set (X d)} {H : V d} {u : ℕ → X d → X d}

theorem intensity_ae (hw : MemLp w 2 c.avg) (hp : periodic c.lattice w)
    (hu : ∀ n, MemLp (u n) 2 c.avg) (hper : ∀ n, periodic c.lattice (u n))
    (ht : Tendsto (fun n => ∫ x, ‖u n x - w x‖^2 ∂c.avg) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => u (φ n) x) atTop (𝓝 (w x)) := by
  have hm : TendstoInMeasure c.avg u atTop w := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    have hE (n : ℕ) : eLpNorm (u n - w) 2 c.avg =
        ENNReal.ofReal (Real.sqrt (∫ x, ‖u n x - w x‖^2 ∂c.avg)) := by
      change _ = ENNReal.ofReal (Real.sqrt (∫ x, ‖(u n - w) x‖^2 ∂c.avg))
      rw [← toLp_sq_eq _ ((hu n).sub hw),Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp,
        ENNReal.ofReal_toReal ((hu n).sub hw).eLpNorm_ne_top]
    simp_rw [hE]
    simpa only [Real.sqrt_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht.sqrt
  obtain ⟨φ,hφ,ha⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ,hφ,periodic.ae_volume (L := c.lattice) ?_ ha⟩
  intro k x
  simp only [hp k x,hper _ k x]

def Error (c : Cell d) (G : X d → Array₂ d) (v : X d → X d) :=
  ∫ x, ‖sym (jac v x) - sym (G x)‖^2 ∂c.avg

theorem sym_diff (A B : Array₂ d) : sym (A-B) = sym A - sym B := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B,sym_add,sym_smul,neg_one_smul,sub_eq_add_neg]

theorem row_le_error (hw : weakGradient c w G) (hs : ContDiff ℝ ∞ v)
    (hp : periodic c.lattice v) (q : X d) (i : Fin d) :
    (∫ x, (row q i (jac v x) - row q i (G x))^2 ∂c.avg) ≤
      ‖row q i‖^2 * (2 * Error c G v) := by
  have h := weakGradient_sub (weakGradient_smooth c (hs.of_le (by simp)) hp) hw
  have hK := periodic_korn h
  simp only [Pi.sub_apply,sym_diff] at hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (sq_nonneg _))
  rw [← integral_const_mul]
  have hm := h.2.2.2.1
  have h₁ := (memLp_clm hm (row q i)).integrable_sq
  simp only [Pi.sub_apply,map_sub] at h₁
  apply integral_mono h₁ (hm.norm.integrable_sq.const_mul _)
  intro x
  dsimp only [Pi.sub_apply]
  rw [← map_sub,← mul_pow,← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((row q i).le_opNorm _) _

def align (c : Cell d) (w v : X d → X d) (x : X d) :=
  v x + ∫ y, w y - v y ∂c.avg

theorem align_smooth (c : Cell d) (w : X d → X d) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (align c w v) := hv.add contDiff_const

theorem align_per (w : X d → X d) (hv : periodic c.lattice v) :
    periodic c.lattice (align c w v) := by
  intro k x
  simp only [align,hv k x]

theorem align_jac (c : Cell d) (w v : X d → X d) :
    jac (align c w v) = jac v := by
  ext x i j
  unfold jac align
  rw [fderiv_add_const]

theorem align_center (hw : MemLp w 2 c.avg) (hv : MemLp v 2 c.avg) :
    (∫ x, (align c w v - w) x ∂c.avg) = 0 := by
  have h (x : X d) : (align c w v - w) x =
      (∫ y, w y - v y ∂c.avg) - (w - v) x := by
    simp only [Pi.sub_apply,align]
    abel
  simp_rw [h]
  rw [integral_sub (integrable_const _) ((hw.sub hv).integrable (by norm_num))]
  simp

theorem aligned_limit (hw : weakGradient c w G)
    (hs : ∀ n, ContDiff ℝ ∞ (u n)) (hp : ∀ n, periodic c.lattice (u n))
    (he : Tendsto (fun n => Error c G (u n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => align c w (u (φ n)) x) atTop (𝓝 (w x)) := by
  have hv (n : ℕ) := weakGradient_smooth c ((hs n).of_le (by simp)) (hp n)
  apply intensity_ae (u := fun n => align c w (u n)) hw.2.2.1 hw.1
    (fun n => memLp_continuous c (align_smooth c w (hs n)).continuous)
    (fun n => align_per w (hp n))
  obtain ⟨s,hs₀,hk⟩ := periodic_korn_poincare c
  have ht : Tendsto (fun n => 2 * Error c G (u n) / s) atTop (𝓝 0) := by
    simpa using (he.const_mul 2).div_const s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => integral_nonneg fun _ => sq_nonneg _
  intro n
  rw [le_div_iff₀' hs₀]
  have h := hk _ _ (weakGradient_sub
    (weakGradient_smooth c ((align_smooth c w (hs n)).of_le (by simp)) (align_per w (hp n))) hw)
      (align_center hw.2.2.1 (hv n).2.2.1)
  simpa only [Pi.sub_apply,align_jac,sym_diff,Error] using h

theorem coherent_of_smooth_limit (hd : dimOK d) (hw : weakGradient c w G)
    (hs : ∀ n, ContDiff ℝ ∞ (u n)) (hp : ∀ n, periodic c.lattice (u n))
    (he : Tendsto (fun n => Error c G (u n)) atTop (𝓝 0))
    (hz : ∀ K : Set (X d), IsCompact K → K ⊆ interior F →
      ∀ᶠ n in atTop, ∀ z ∈ K, H + sym (jac (u n) z) = 0) :
    Coherent (trivialBasis d) F (total H w) := by
  apply coherent_of_increments hd (c := c) _ hw.1
  · intro i
    apply small_increments hw
    intro q η hη
    have ht : Tendsto (fun n => ‖row q i‖^2 * (2 * Error c G (u n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (he.const_mul 2).const_mul (‖row q i‖ ^ 2)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    exact ⟨u n,hs n,hp n,(row_le_error hw (hs n) (hp n) q i).trans hn.le⟩
  · obtain ⟨φ,hφ,ha⟩ := aligned_limit hw hs hp he
    apply smooth_limit (v := fun n => align c w (u (φ n)))
      (fun n => align_smooth c w (hs _)) ha
    intro K hK hF
    simp only [align_jac]
    exact hφ.tendsto_atTop.eventually (hz K hK hF)

end Milton.P8.Rigid
