import Milton.P9.Clearance

/-! Direct and translated face loads from a central block.
The right hand side F is prescribed for the network stress. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff
variable {d M : ℕ}

def demand (S T : V d) (P Q : FacePressure d M) (x : X d) : X d :=
  ∑ i, (perFace i (P i) (column T i) x - perFace i (Q i) (column S i) (x - step M i))

structure Link (L : Lattice d) (M : ℕ) (w : ℝ) (H : V d) (σ : Field d)
    (F : X d → X d) : Prop where
  smooth : ContDiff ℝ ∞ σ
  inside : tsupport σ ⊆ bulk d M w
  center : ∀ x ∈ core d M w, σ x = H
  loads : ∃ (g : X d → X d) (f : Fin d → X d → X d),
    Continuous g ∧ (∀ i, Continuous (f i)) ∧
    tsupport g ⊆ openPeriod L ∩ shifted L (baseShift d w) ∧
    (∀ i, tsupport (f i) ⊆ openPeriod L) ∧
    (∀ i x, x ∈ tsupport (f i) → x + periodStep L i ∈ shifted L (baseShift d w)) ∧
    (∀ x, divStress σ x = g x + ∑ i, f i x) ∧
    (∀ x, F x = -g x - ∑ i, f i (x - periodStep L i)) ∧
    ∀ j k, ∑ i, periodStep L i k * (∫ x, f i x j) =
      volume.real (openPeriod L) * H.val (j,k)

end Milton.P9
