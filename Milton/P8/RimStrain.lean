import Milton.P8.RimScale
import Milton.Common.DoubleCurl

/-!
# Smooth strains on small copies

Multiplying the rescaled displacement by the cutoff creates a strain
error proportional to the copy size. Every compactly supported smooth
displacement gives a strain of zero integral on all of physical space.
-/
noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {z : Field d} {F : V d}
  {ζ : X d → ℝ} {r : ℝ} {w : X d → X d}

def symGrad (w : X d → X d) : Field d := fun x => sym (jac w x)

theorem symGrad_continuous (hw : ContDiff ℝ ∞ w) : Continuous (symGrad w) :=
  (symMap d).continuous.comp (continuous_jac (hw.of_le (by simp)))

theorem symGrad_periodic (hw : ContDiff ℝ ∞ w) (hp : periodic L w) :
    periodic L (symGrad w) :=
  fun n x => congrArg sym (periodic_jac (hw.of_le (by simp)) hp n x)

theorem grad_entry (hw : ContDiff ℝ ∞ w) (x : X d) (i j : Fin d) :
    jac w x i j = partialX j (fun y => w y i) x :=
  jac_entry (hw.of_le (by simp)) x i j

theorem symGrad_mean (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫ x, symGrad w x) = 0 := by
  have hs : HasCompactSupport (symGrad w) := by
    apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hj : jac w x = 0 := by
      unfold jac
      rw [fderiv_of_notMem_tsupport ℝ hn]
      rfl
    exact hx (by simp [symGrad,hj,sym_zero])
  apply integral_eq_zero_of_entry ((symGrad_continuous hw).integrable_of_hasCompactSupport hs)
  intro i j
  have hcomp (i : Fin d) : HasCompactSupport (fun x => w x i) :=
    hc.comp_left (g := fun v : X d => v i) rfl
  have hi (a b : Fin d) : Integrable (fun x => jac w x a b) := by
    simp_rw [grad_entry hw]
    exact (partialX_contDiff (contDiff_pi.mp hw a) b).continuous.integrable_of_hasCompactSupport
      (compact_partialX (hcomp a) b)
  have hz (a b : Fin d) : (∫ x, jac w x a b) = 0 := by
    simp_rw [grad_entry hw]
    exact integral_partialX_compact (contDiff_pi.mp hw a) (hcomp a) b
  change (∫ x, (jac w x i j + jac w x j i)/2) = 0
  rw [integral_div, integral_add (hi i j) (hi j i), hz, hz]
  norm_num

def copiedDisp (w : X d → X d) (ζ : X d → ℝ) (r : ℝ) (x : X d) : X d :=
  (r * ζ x) • w (r⁻¹ • x)

theorem copiedDisp_smooth (hw : ContDiff ℝ ∞ w) (hζ : ContDiff ℝ ∞ ζ) (r : ℝ) :
    ContDiff ℝ ∞ (copiedDisp w ζ r) :=
  (contDiff_const.mul hζ).smul (hw.comp (by fun_prop))

theorem copiedDisp_support (w : X d → X d) (ζ : X d → ℝ) (r : ℝ) :
    tsupport (copiedDisp w ζ r) ⊆ tsupport ζ := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [copiedDisp,h])

theorem copiedDisp_jac (hw : ContDiff ℝ ∞ w) (hζ : ContDiff ℝ ∞ ζ)
    (hr : 0 < r) (x : X d) (i j : Fin d) :
    jac (copiedDisp w ζ r) x i j =
      ζ x * jac w (r⁻¹ • x) i j + r * partialX j ζ x * w (r⁻¹ • x) i := by
  rw [grad_entry (copiedDisp_smooth hw hζ r), grad_entry hw]
  let f (y : X d) := w y i
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mp hw i
  change partialX j (fun y => r * ζ y * f (r⁻¹ • y)) x =
    ζ x * partialX j f (r⁻¹ • x) + r * partialX j ζ x * f (r⁻¹ • x)
  have hfs : ContDiff ℝ ∞ (fun y => f (r⁻¹ • y)) :=
    hf.comp (by fun_prop)
  rw [partialX_mul (contDiff_const.mul hζ) hfs, partialX_scale hf,
    partialX_mul contDiff_const hζ, partialX_const]
  have hn := hr.ne'
  field_simp
  ring

theorem strain_error (hw : ContDiff ℝ ∞ w) (hp : periodic L w)
    (hζ : ContDiff ℝ ∞ ζ) :
    errorSmall (symGrad w) ζ (fun r => symGrad (copiedDisp w ζ r)) := by
  intro i j
  have he (a b : Fin d) : Small (fun r x => r * partialX b ζ x * w (r⁻¹ • x) a) :=
    Small.product tendsto_scale (partialX_contDiff hζ b).continuous
      (contDiff_pi.mp hw a).continuous (L := L)
      (fun n x => congrFun (hp n x) a)
  apply ((he i j).add (he j i)).half.congr
  intro r hr x
  change (jac (copiedDisp w ζ r) x i j + jac (copiedDisp w ζ r) x j i)/2 -
    ζ x * ((jac w (r⁻¹ • x) i j + jac w (r⁻¹ • x) j i)/2) = _
  rw [copiedDisp_jac hw hζ hr, copiedDisp_jac hw hζ hr]
  ring

theorem strain_copies (hw : ContDiff ℝ ∞ w) (hp : periodic L w)
    (he : ∀ x, z x = F + sym (jac w x)) : Copies .void F z := by
  apply copies_of_error (symGrad_continuous hw) (symGrad_periodic hw hp) he
  intro ζ hs hc ht
  refine ⟨fun r => symGrad (copiedDisp w ζ r), strain_error hw hp hs, fun r hr => ?_⟩
  have hw' := copiedDisp_smooth hw hs r
  have hs' := copiedDisp_support w ζ r
  have hc' : HasCompactSupport (copiedDisp w ζ r) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hs'
  refine ⟨symGrad_continuous hw', fun x hx => ?_,
    correction_mean F (symGrad_continuous hw')
      (fun _ hx => jac_zero_off (hs'.trans ht) hx) (symGrad_mean hw' hc'), ?_⟩
  · apply congrArg sym
    funext i j
    rw [copiedDisp_jac hw hs hr, hx.eq_of_nhds, partialX_congr hx, partialX_const]
    ring
  · exact ⟨copiedDisp w ζ r, hw', hs'.trans ht, fun _ => rfl⟩

end Milton.P8.Rim
