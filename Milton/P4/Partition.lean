import Milton.P4.Masks

/-!
# Finite measurable partitions with two matrix values

The first label is the whole gradient matrix. The second is the
selection retained in the coarse current. No finite mesh or geometric
regularity of the sets is needed.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory Set Matrix
open scoped Milton.P6 InnerProductSpace Classical Matrix.Norms.Frobenius

structure Label where
  F : Mat
  U : Mat

def Label.P (l : Label) : Mat := l.F - l.U

structure Label.Valid (L : ℝ) (l : Label) : Prop where
  symm : l.U.IsSymm
  pos : l.P.PosSemidef
  orth : l.P * l.U = 0
  bound : 6 * ‖l.F‖ ≤ L

namespace Label
variable {L : ℝ} {l : Label}

theorem Valid.symmP (h : Valid L l) : l.P.IsSymm :=
  isHermitian_iff_isSymm.mp h.pos.1

theorem Valid.dot_zero (h : Valid L l) : dot l.P l.U = 0 := by
  rw [dot, h.symmP.eq, h.orth, trace_zero]

theorem Valid.square (h : Valid L l) : ‖l.P‖^2 + ‖l.U‖^2 = ‖l.F‖^2 := by
  have hi : l.P + l.U = l.F := sub_add_cancel _ _
  rw [← hi, mnorm_add, h.dot_zero, mul_zero, add_zero]

theorem Valid.sizeU (h : Valid L l) : ‖l.U‖ ≤ L := by
  have hb : ‖l.U‖ ≤ ‖l.F‖ :=
    le_of_sq_le_sq (by linarith only [h.square, sq_nonneg ‖l.P‖]) (norm_nonneg _)
  linarith only [h.bound, hb, norm_nonneg l.F]

theorem Valid.traceU (h : Valid L l) : |l.U.trace| ≤ L := by
  have hb : ‖l.U‖ ≤ ‖l.F‖ :=
    le_of_sq_le_sq (by linarith only [h.square, sq_nonneg ‖l.P‖]) (norm_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (Milton.P4.trace_le _).trans (by linarith only [h.bound, hb, norm_nonneg l.F])

theorem Valid.traceP (h : Valid L l) : |l.P.trace| ≤ L := by
  have hb : ‖l.P‖ ≤ ‖l.F‖ :=
    le_of_sq_le_sq (by linarith only [h.square, sq_nonneg ‖l.U‖]) (norm_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (Milton.P4.trace_le _).trans (by linarith only [h.bound, hb, norm_nonneg l.F])

theorem Valid.trace_nonneg (h : Valid L l) : 0 ≤ l.P.trace :=
  h.pos.trace_nonneg

theorem Valid.moment (h : Valid L l) : dot l.F l.U = ‖l.U‖^2 := by
  have hi : l.P + l.U = l.F := sub_add_cancel _ _
  rw [← hi, add_dot, h.dot_zero, zero_add, dot_self]

theorem Valid.area (h : Valid L l) : l.U.trace^2 = ‖l.U‖^2 + 2 * Milton.P4.area l.U := by
  have ha := area_eq l.U
  rw [h.symm.eq, sub_self, norm_zero] at ha
  linarith only [ha]

end Label

inductive Partition where
  | tile (S : Set T) (l : Label)
  | join (p q : Partition)

namespace Partition

def region : Partition → Set T
  | tile S _ => S
  | join p q => p.region ∪ q.region

def total : Partition → (Label → ℝ) → ℝ
  | tile S l, f => f l * volume.real S
  | join p q, f => p.total f + q.total f

def scalar : Partition → (Label → ℝ) → H
  | tile S l, f => (f l:ℂ) • mask S
  | join p q, f => p.scalar f + q.scalar f

def field : Partition → (Label → Mat) → Ix → W
  | tile S l, f, i => col S (f l) i
  | join p q, f, i => p.field f i + q.field f i

inductive Clean (L : ℝ) : Partition → Prop
  | tile {S : Set T} {l : Label} (hs : MeasurableSet S) (hl : Label.Valid L l) :
      Clean L (.tile S l)
  | join {p q : Partition} (hp : Clean L p) (hq : Clean L q)
      (hd : Disjoint p.region q.region) : Clean L (.join p q)

variable {p q : Partition} {L : ℝ}

theorem Clean.meas (hp : Clean L p) : MeasurableSet p.region := by
  induction hp with
  | tile hs _ => exact hs
  | join _ _ _ ih ik => exact ih.union ik

theorem Clean.mass (hp : Clean L p) (c : ℝ) :
    p.total (fun _ => c) = c * volume.real p.region := by
  induction hp with
  | tile => rfl
  | join hp hq hd ih ik =>
    rw [total, ih, ik, region, measureReal_union hd hq.meas, mul_add]

theorem Clean.upper (hp : Clean L p) {f g : Label → ℝ}
    (h : ∀ l, Label.Valid L l → f l ≤ g l) : p.total f ≤ p.total g := by
  induction hp with
  | tile _ hl => exact mul_le_mul_of_nonneg_right (h _ hl) measureReal_nonneg
  | join _ _ _ ih ik => exact add_le_add ih ik

theorem total_add (p : Partition) (f g : Label → ℝ) :
    p.total (fun l => f l + g l) = p.total f + p.total g := by
  induction p with
  | tile S l => rw [total, add_mul]; rfl
  | join p q ih ik => rw [total, ih, ik, total, total]; abel

theorem total_mul (p : Partition) (c : ℝ) (f : Label → ℝ) :
    p.total (fun l => c * f l) = c * p.total f := by
  induction p with
  | tile S l => rw [total, mul_assoc]; rfl
  | join p q ih ik => rw [total, ih, ik, total, mul_add]

theorem Clean.field_mem (hp : Clean L p) (f : Label → Mat) (i : Ix) :
    p.field f i ∈ phase p.region := by
  induction hp with
  | tile hs _ => exact col_mem hs _ _
  | join _ _ _ ih ik =>
    exact (phase _).add_mem (inside_mono subset_union_left ih) (inside_mono subset_union_right ik)

theorem Clean.scalar_mem (hp : Clean L p) (f : Label → ℝ) (i : Ix) :
    axis i (p.scalar f) ∈ phase p.region := by
  induction hp with
  | tile hs _ =>
    rw [scalar, map_smul]
    exact (phase _).smul_mem _ (axis_mask_mem hs i)
  | join _ _ _ ih ik =>
    rw [scalar, map_add]
    exact (phase _).add_mem (inside_mono subset_union_left ih) (inside_mono subset_union_right ik)

theorem Clean.pair_field (hp : Clean L p) (f g : Label → Mat) :
    pair (p.field f) (p.field g) = p.total (fun l => dot (f l) (g l)) := by
  induction hp with
  | tile hs _ => exact col_pair hs _ _
  | join hp hq hd ih ik =>
    rw [total, ← ih, ← ik]
    exact split_pair hd (hp.field_mem f) (hq.field_mem f) (hp.field_mem g) (hq.field_mem g)

theorem Clean.field_norm (hp : Clean L p) (f : Label → Mat) :
    energy (p.field f) = p.total (fun l => ‖f l‖^2) := by
  simp only [← pair_self, hp.pair_field, dot_self]

theorem Clean.field_trace (hp : Clean L p) (f : Label → Mat) :
    pair dir (p.field f) = p.total (fun l => (f l).trace) := by
  induction hp with
  | tile hs _ => exact col_trace hs _
  | join hp hq hd ih ik =>
    rw [total, ← ih, ← ik]
    simp only [pair, field, inner_add_right, Finset.sum_add_distrib]

theorem Clean.scalar_norm (hp : Clean L p) (f : Label → ℝ) :
    ‖p.scalar f‖^2 = p.total (fun l => (f l)^2) := by
  induction hp with
  | @tile S l hs _ =>
    rw [total, scalar, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mask, norm_indicator2 hs, Real.sq_sqrt measureReal_nonneg]
  | join hp hq hd ih ik =>
    have hn := split_norm hd (hp.scalar_mem f 0) (hq.scalar_mem f 0)
    rw [← map_add, LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map] at hn
    rw [total, scalar, hn, ih, ik]

theorem Clean.scalar_mean (hp : Clean L p) (f : Label → ℝ) :
    ⟪mode 0,p.scalar f⟫_ℂ = (p.total f:ℂ) := by
  induction hp with
  | tile hs _ => rw [scalar, inner_smul_right, mask_inner hs, total, Complex.ofReal_mul]
  | join _ _ _ ih ik => rw [scalar, inner_add_right, ih, ik, total, Complex.ofReal_add]

theorem Clean.total_congr (hp : Clean L p) {f g : Label → ℝ}
    (h : ∀ l, Label.Valid L l → f l = g l) : p.total f = p.total g :=
  le_antisymm (hp.upper fun l hl => (h l hl).le) (hp.upper fun l hl => (h l hl).ge)

def trP (l : Label) := l.P.trace
def trU (l : Label) := l.U.trace
def signed (l : Label) := area l.U

theorem Clean.meanF (hp : Clean L p) :
    pair dir (p.field Label.F) = p.total trP + p.total trU := by
  rw [hp.field_trace, ← total_add]
  exact hp.total_congr fun l _ => by simp [trP, trU, Label.P]

theorem Clean.moment (hp : Clean L p) :
    pair (p.field Label.F) (p.field Label.U) = energy (p.field Label.U) := by
  rw [hp.pair_field, hp.field_norm]
  exact hp.total_congr fun _ h => h.moment

theorem Clean.signed_area (hp : Clean L p) :
    ‖p.scalar trU‖^2 = energy (p.field Label.U) + 2 * p.total signed := by
  rw [hp.scalar_norm, hp.field_norm, ← total_mul, ← total_add]
  exact hp.total_congr fun _ h => h.area

theorem Clean.size (hp : Clean L p) :
    energy (p.field Label.U) ≤ L^2 * volume.real p.region := by
  rw [hp.field_norm, ← hp.mass]
  exact hp.upper fun _ h => pow_le_pow_left₀ (norm_nonneg _) h.sizeU 2

theorem Clean.norm_scalar (hp : Clean L p) {f : Label → ℝ}
    (hf : ∀ l, Label.Valid L l → |f l| ≤ L) :
    ‖p.scalar f‖^2 ≤ L^2 * volume.real p.region := by
  rw [hp.scalar_norm, ← hp.mass]
  exact hp.upper fun l h => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf l h) 2

theorem fieldP (p : Partition) (i : Ix) :
    p.field Label.P i = p.field Label.F i - p.field Label.U i := by
  induction p with
  | tile S l => exact col_sub S _ _ _
  | join p q ih ik => simp only [field, ih, ik]; abel

theorem trace_sum (p : Partition) :
    p.scalar (fun l => l.F.trace) = p.scalar trP + p.scalar trU := by
  induction p with
  | tile S l =>
    rw [scalar, scalar, scalar, ← add_smul, ← Complex.ofReal_add]
    simp only [trP,trU,Label.P,Matrix.trace_sub, sub_add_cancel]
  | join p q ih ik => simp only [scalar, ih, ik]; abel

end Partition
end Milton.P4.Spatial
