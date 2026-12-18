import Milton.P11.Stress

/-! Smooth periodic Airy tests, with an arbitrary constant mean. -/
noncomputable section
namespace Milton.P11

open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

def m2 (a b c : ℝ) : V 2 :=
  ⟨WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then if ij.1 = 0 then a else c else b), by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

@[simp] theorem m2_00 (a b c : ℝ) : (m2 a b c).val (0,0) = a := rfl
@[simp] theorem m2_01 (a b c : ℝ) : (m2 a b c).val (0,1) = b := rfl
@[simp] theorem m2_10 (a b c : ℝ) : (m2 a b c).val (1,0) = b := rfl
@[simp] theorem m2_11 (a b c : ℝ) : (m2 a b c).val (1,1) = c := rfl

theorem m2_zero : m2 0 0 0 = 0 := by
  apply plane_ext <;> rfl

theorem m2_add (a b c d e f : ℝ) :
    m2 a b c + m2 d e f = m2 (a+d) (b+e) (c+f) := by
  apply plane_ext <;> rfl

theorem m2_smooth {u v w : X 2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => m2 (u x) (v x) (w x)) := by
  have h (a b c : ℝ) : m2 a b c =
      a • m2 1 0 0 + b • m2 0 1 0 + c • m2 0 0 1 := by
    apply plane_ext <;> simp
  rw [show (fun x => m2 (u x) (v x) (w x)) = _ from funext (fun x => h (u x) (v x) (w x))]
  exact ((hu.smul contDiff_const).add (hv.smul contDiff_const)).add (hw.smul contDiff_const)

/-- The Hessian cofactor in physical coordinates. -/
def airy (f : X 2 → ℝ) : Field 2 := fun x => m2
  (partialX 1 (partialX 1 f) x) (-(partialX 0 (partialX 1 f) x))
  (partialX 0 (partialX 0 f) x)

variable {f g : X 2 → ℝ} {L : Lattice 2}

theorem partialX_local {x : X 2} (h : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    partialX i f =ᶠ[𝓝 x] partialX i g := by
  exact (h.eventuallyEq_nhds).mono fun _ hx => partialX_congr hx i

theorem airy_local {x : X 2} (h : f =ᶠ[𝓝 x] g) : airy f x = airy g x := by
  simp only [airy, partialX_congr (partialX_local h _)]

theorem airy_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X 2) :
    airy (fun y => f y + g y) x = airy f x + airy g x := by
  have he (i : Fin 2) : partialX i (fun y => f y + g y) =
      fun y => partialX i f y + partialX i g y := funext (partialX_add hf hg i)
  simp only [airy, he, partialX_add (partialX_contDiff hf _) (partialX_contDiff hg _),
    neg_add, m2_add]

theorem airy_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (airy f) :=
  m2_smooth (partialX_contDiff (partialX_contDiff hf _) _)
    (partialX_contDiff (partialX_contDiff hf _) _).neg
    (partialX_contDiff (partialX_contDiff hf _) _)

theorem airy_periodic (hf : ContDiff ℝ ∞ f) (hp : periodic L f) : periodic L (airy f) := by
  have h (i j : Fin 2) : periodic L (partialX i (partialX j f)) :=
    partialX_periodic (partialX_contDiff hf j) (partialX_periodic hf hp j) i
  intro n x
  simp only [airy, h _ _ n x]

theorem mean_entry {y : Field 2} {c : Cell 2} (hy : Integrable y c.avg) (i j : Fin 2) :
    (∫ x, y x ∂c.avg).val (i,j) = ∫ x, (y x).val (i,j) ∂c.avg :=
  ((coeff i j).integral_comp_comm hy).symm

theorem airy_zero (c : Cell 2) (hf : ContDiff ℝ ∞ f) (hp : periodic c.lattice f) :
    (∫ x, airy f x ∂c.avg) = 0 := by
  have he (i j : Fin 2) : (∫ x, partialX i (partialX j f) x ∂c.avg) = 0 :=
    integral_fderiv_periodic ((partialX_contDiff hf j).of_le (by simp))
      (partialX_periodic hf hp j) (Pi.single i 1)
  have hi : Integrable (airy f) c.avg :=
    integrable_period_continuous _ (airy_smooth hf).continuous
  apply plane_ext <;> rw [mean_entry hi] <;>
    simp only [airy, m2_00, m2_01, m2_11, integral_neg, he, neg_zero] <;> rfl

theorem airy_div (hf : ContDiff ℝ ∞ f) (x : X 2) (i : Fin 2) :
    ∑ j, fderiv ℝ (fun y => (airy f y).val (i,j)) x (Pi.single j 1) = 0 := by
  have hn {h : X 2 → ℝ} (_hh : ContDiff ℝ ∞ h) (i : Fin 2) :
      partialX i (fun y => -h y) x = - partialX i h x := by
    simp only [partialX, fderiv_fun_neg, neg_apply]
  fin_cases i
  · change ∑ j, partialX j (fun y => (airy f y).val (0,j)) x = 0
    simp only [Fin.sum_univ_two, airy, m2_00, m2_01,
      hn (partialX_contDiff (partialX_contDiff hf _) _)]
    rw [partialX_comm (partialX_contDiff hf 1), add_neg_cancel]
  · change ∑ j, partialX j (fun y => (airy f y).val (1,j)) x = 0
    simp only [Fin.sum_univ_two, airy, m2_10, m2_11,
      hn (partialX_contDiff (partialX_contDiff hf _) _)]
    have h : partialX 0 (partialX 1 f) = partialX 1 (partialX 0 f) :=
      funext fun z => partialX_comm hf 0 1 z
    rw [h, partialX_comm (partialX_contDiff hf 0), neg_add_cancel]

theorem airy_stress (c : Cell 2) (hf : ContDiff ℝ ∞ f) (hp : periodic c.lattice f)
    (H : V 2) : stress c H (fun x => H + airy f x) := by
  have h := stress_smooth c 0 (airy_smooth hf) (airy_periodic hf hp)
    (airy_zero c hf hp) (airy_div hf)
  have hh := stress_add (stress_const c H) h
  rw [add_zero] at hh
  exact hh

end Milton.P11
