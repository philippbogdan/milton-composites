import Milton.P9.SweepSections
import Milton.P9.CompactMoments

/-!
# Divergence of the paired stresses

For each straight beam, only the axial coefficient contributes to
the divergence. Its derivative separates into an end load and a
central term. Subtracting the two central terms leaves the collar.
-/

noncomputable section
namespace Milton.P9.PressureSweep
open Milton.Elastic Milton.Elastic.Frame MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {p u : ℝ → ℝ} {r w : ℝ} {i : Fin d} {o m l x : X d} {a b : ℝ}

def beam (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (y m : X d) (a : ℝ) : V d :=
  (density i p r m y * (a * u (y i))) • sym (fun j k => m j * m k)

def stress (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (D : Taper w) (o m l : X d) (a b : ℝ) :
    Field d := fun x =>
  beam i p r D.down (x-o) m a + beam i p r D.up (x-o) l b

def kick (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (D : Taper w)
    (y m : X d) (a : ℝ) : X d :=
  D.dc (y i) • ((density i p r m y * a) • m)

def collar (i : Fin d) (p : ℝ → ℝ) (r : ℝ) (D : Taper w)
    (o m l : X d) (a b : ℝ) (x : X d) : X d :=
  kick i p r D (x-o) l b - kick i p r D (x-o) m a

theorem beam_eq :
    (fun x => beam i p r u (x-o) m a) =
      axialStress i (trackLine i o m) (fun _ => m) (fun _ => scaled p r)
        (fun t => a * u (t-o i)) := by
  funext x
  ext ⟨j,k⟩
  rw [beam,density_eq]
  change sectionDensity i (trackLine i o m) (fun _ => scaled p r) x *
    (a * u (x i - o i)) * ((m j * m k + m k * m j) / 2) =
    entryFn (axialStress i (trackLine i o m) (fun _ => m)
      (fun _ => scaled p r) (fun t => a * u (t-o i))) j k x
  rw [axialStress_entry]
  ring

theorem taper_smooth (hu : ContDiff ℝ ∞ u) (a s : ℝ) :
    ContDiff ℝ ∞ (fun t => a * u (t-s)) :=
  contDiff_const.mul (hu.comp (contDiff_id.sub contDiff_const))

theorem taper_deriv (hu : ContDiff ℝ ∞ u) (a s t : ℝ) :
    deriv (fun t => a * u (t-s)) t = a * deriv u (t-s) := by
  have hd : HasDerivAt (fun t => u (t-s)) (deriv u (t-s) * 1) t :=
    ((contDiff_infty_iff_deriv.mp hu).1 (t-s)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const s)
  rw [(hd.const_mul a).deriv,mul_one]

theorem beam_smooth (h : Profile p r) (hu : ContDiff ℝ ∞ u)
    (i : Fin d) (o m : X d) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => beam i p r u (x-o) m a) := by
  rw [beam_eq]
  exact axialStress_smooth (trackLine_smooth i o m) contDiff_const
    (fun _ => h.scaled_smooth) (taper_smooth hu a _)

theorem beam_div (h : Profile p r) (hu : ContDiff ℝ ∞ u)
    (hm : m i = 1) (a : ℝ) (o x : X d) (j : Fin d) :
    divStress (fun x => beam i p r u (x-o) m a) x j =
      density i p r m (x-o) * (a * deriv u ((x-o) i)) * m j := by
  rw [beam_eq,density_eq]
  have hd := axialStress_div (i := i) (p := fun _ => scaled p r)
    (v := fun _ => m) (trackLine_smooth i o m) contDiff_const
    (fun _ => h.scaled_smooth) (taper_smooth hu a (o i))
    (trackLine_deriv i o m) (fun _ => hm) x j
  refine hd.trans ?_
  rw [deriv_const,mul_zero,add_zero,taper_deriv hu,Pi.sub_apply]
  simp only [mul_assoc]

theorem stress_smooth (h : Profile p r) (D : Taper w) (i : Fin d) (o m l : X d) (a b : ℝ) :
    ContDiff ℝ ∞ (stress i p r D o m l a b) :=
  (beam_smooth h D.down_smooth i o m a).add (beam_smooth h D.up_smooth i o l b)

theorem kick_smooth (h : Profile p r) (D : Taper w) (i : Fin d) (o m : X d) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => kick i p r D (x-o) m a) :=
  (D.dc_smooth.comp (show ContDiff ℝ ∞ (fun x : X d => (x-o) i) by fun_prop)).smul
    (((density_smooth h i o m).mul contDiff_const).smul contDiff_const)

theorem collar_smooth (h : Profile p r) (D : Taper w) (i : Fin d) (o m l : X d) (a b : ℝ) :
    ContDiff ℝ ∞ (collar i p r D o m l a b) :=
  (kick_smooth h D i o l b).sub (kick_smooth h D i o m a)

theorem stress_div (h : Profile p r) (D : Taper w) (o : X d) (hm : m i = 1)
    (hl : l i = 1) (a b : ℝ) (x : X d) :
    divStress (stress i p r D o m l a b) x =
      load i p r D.lo o m x • (a • m) - load i p r D.hi o l x • (b • l) +
        collar i p r D o m l a b x := by
  unfold stress
  rw [divStress_add (beam_smooth h D.down_smooth i o m a)
    (beam_smooth h D.up_smooth i o l b)]
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,load,collar,kick,
    beam_div h D.down_smooth hm,beam_div h D.up_smooth hl,D.deriv_down,D.deriv_up]
  ring

theorem straight (D : Taper w) (hm : m = l) (ha : a = b) (x : X d) :
    collar i p r D o m l a b x = 0 := by rw [collar,hm,ha,sub_self]

end Milton.P9.PressureSweep
