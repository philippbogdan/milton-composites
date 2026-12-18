import Milton.Common.DoubleCurl
import Milton.Common.SmoothCutoff
import Milton.Defs.P8

/-! A localized constant symmetric stress, with zero integral and
pointwise equilibrium. In dimension d ≥ 2 the quadratic potential
is normalized by d(d-1). -/

noncomputable section
namespace Milton.Elastic.StressPotential

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

namespace Constant

def coeff (T : V d) (i j : Fin d) : ℝ := T.val (i,j) / (d * ((d:ℝ)-1))

theorem coeff_sym (T : V d) (i j : Fin d) : coeff T i j = coeff T j i := by
  unfold coeff
  rw [T.property i j]

def term (a : ℝ) (s t : Fin d) : Scalar d := fun x => a * x s * x t

def potential (T : V d) : Four d := fun i k j l x =>
    term (coeff T i j) k l x - term (coeff T k j) i l x -
      term (coeff T i l) k j x + term (coeff T k l) i j x

theorem coord (s : Fin d) : ContDiff ℝ ∞ (fun x : X d => x s) :=
  (ContinuousLinearMap.proj s : X d →L[ℝ] ℝ).contDiff

theorem coord_deriv (l s : Fin d) (x : X d) :
    partialX l (fun y : X d => y s) x = if s = l then 1 else 0 := by
  let L : X d →L[ℝ] ℝ := ContinuousLinearMap.proj s
  change fderiv ℝ L x (Pi.single l 1) = _
  rw [L.hasFDerivAt.fderiv]
  change (Pi.single l (1:ℝ) : X d) s = _
  simp [Pi.single_apply]

theorem smooth (a : ℝ) (s t : Fin d) : ContDiff ℝ ∞ (term a s t) :=
  (contDiff_const.mul (coord s)).mul (coord t)

theorem isPotential (T : V d) : Potential (potential T) := by
  constructor
  · intro i k j l
    exact (((smooth _ _ _).sub (smooth _ _ _)).sub (smooth _ _ _)).add (smooth _ _ _)
  · intro i k j l
    funext x
    unfold potential term
    rw [coeff_sym T j i, coeff_sym T j k, coeff_sym T l i, coeff_sym T l k]
    ring
  · intro i k j l
    funext x
    unfold potential term
    ring

theorem term_deriv (a : ℝ) (s t l : Fin d) :
    partialX l (term a s t) = fun x =>
      a * x s * (if t = l then 1 else 0) + x t * (a * (if s = l then 1 else 0)) := by
  funext x
  unfold term
  rw [partialX_mul (contDiff_const.mul (coord s)) (coord t),
    partialX_mul contDiff_const (coord s), partialX_const, coord_deriv, coord_deriv]
  ring

theorem term_twice (a : ℝ) (s t k l : Fin d) (x : X d) :
    partialX k (partialX l (term a s t)) x =
      a * (if s = k then 1 else 0) * (if t = l then 1 else 0) +
      a * (if s = l then 1 else 0) * (if t = k then 1 else 0) := by
  rw [term_deriv, partialX_add ((contDiff_const.mul (coord s)).mul contDiff_const)
    ((coord t).mul contDiff_const)]
  rw [partialX_mul (contDiff_const.mul (coord s)) contDiff_const,
    partialX_mul contDiff_const (coord s), partialX_mul (coord t) contDiff_const]
  simp only [coord_deriv, partialX_const]
  ring

theorem twice_sub {a b : Scalar d} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (k l : Fin d) (x : X d) :
    partialX k (partialX l (fun y => a y - b y)) x =
      partialX k (partialX l a) x - partialX k (partialX l b) x := by
  rw [show partialX l (fun y => a y - b y) =
        (fun y => partialX l a y - partialX l b y) from funext (partialX_sub ha hb l)]
  exact partialX_sub (partialX_contDiff ha l) (partialX_contDiff hb l) k x

theorem twice_add {a b : Scalar d} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (k l : Fin d) (x : X d) :
    partialX k (partialX l (fun y => a y + b y)) x =
      partialX k (partialX l a) x + partialX k (partialX l b) x := by
  rw [show partialX l (fun y => a y + b y) =
        (fun y => partialX l a y + partialX l b y) from funext (partialX_add ha hb l)]
  exact partialX_add (partialX_contDiff ha l) (partialX_contDiff hb l) k x

theorem eval_twice (T : V d) (i k j l : Fin d) (x : X d) :
    twice (potential T) i k j l x = coeff T i j +
        (if k = l then coeff T i j else 0)
      - ((if i = k then coeff T k j else 0) +
        (if i = l then if l = k then coeff T k j else 0 else 0))
      - ((if j = l then coeff T i l else 0) +
        (if j = k then if k = l then coeff T i l else 0 else 0))
      + ((if i = k then if j = l then coeff T k l else 0 else 0) +
        (if i = l then if j = k then coeff T k l else 0 else 0)) := by
  unfold twice potential
  rw [twice_add (((smooth _ _ _).sub (smooth _ _ _)).sub (smooth _ _ _)) (smooth _ _ _),
    twice_sub ((smooth _ _ _).sub (smooth _ _ _)) (smooth _ _ _),
    twice_sub (smooth _ _ _) (smooth _ _ _)]
  simp only [term_twice, mul_one, mul_ite, mul_zero]
  simp [eq_comm, ← ite_and, and_comm]

theorem curl_eval (T : V d) (hd : 1 < d) (i j : Fin d) (x : X d) :
    curlEntry (potential T) i j x = T.val (i,j) := by
  unfold curlEntry
  simp only [eval_twice, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [coeff_sym T j i]
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  unfold coeff
  field_simp [show (d:ℝ) ≠ 0 by linarith, show (d:ℝ)-1 ≠ 0 by linarith]
  ring

end Constant

/-- Local multiplication of a smooth stress potential by a cutoff. -/
def localize (ζ : Scalar d) (P : Four d) : Four d :=
  fun i k j l x => ζ x * P i k j l x

theorem localize_potential {P : Four d} (hP : Potential P)
    {ζ : Scalar d} (hζ : ContDiff ℝ ∞ ζ) : Potential (localize ζ P) := by
  constructor
  · exact fun i k j l => hζ.mul (hP.smooth i k j l)
  · intro i k j l
    funext x
    simp only [localize, hP.swap i k j l]
  · intro i k j l
    funext x
    simp only [localize, hP.skew i k j l, mul_neg]

theorem localize_eq {ζ : Scalar d} (P : Four d) {x : X d}
    (hζ : ζ =ᶠ[𝓝 x] (fun _ => 1)) (i j : Fin d) :
    curlEntry (localize ζ P) i j x = curlEntry P i j x := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have he : localize ζ P i k j l =ᶠ[𝓝 x] P i k j l := by
    filter_upwards [hζ] with y hy
    simp [localize, hy]
  unfold twice
  apply partialX_congr
  filter_upwards [he.eventuallyEq_nhds] with y hy
  exact partialX_congr hy l

/-- A constant symmetric stress in a chosen compact region and a smooth
equilibrated extension supported inside the prescribed open set. -/
theorem constant_cutoff_all {K U : Set (X d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (T : V d) (hd : 1 < d) :
    ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ U ∧
      (∀ x i, ∑ j, partialX j (entryFn τ i j) x = 0) ∧
      (∀ x ∈ K, τ x = T) ∧ (∫ x, τ x) = 0 := by
  obtain ⟨ζ, hs, hc, hu, _, he⟩ := Milton.smooth_cutoff hK hU hKU
  let P := localize ζ (Constant.potential T)
  have hp : Potential P := localize_potential (Constant.isPotential T) hs
  have hsub (i k j l : Fin d) : tsupport (P i k j l) ⊆ tsupport ζ :=
    tsupport_mul_subset_left
  have hcompact : IsCompact (tsupport ζ) := hc
  have hsupport : tsupport (curl P) ⊆ tsupport ζ := curl_support hcompact.isClosed hsub
  refine ⟨curl P, curl_smooth hp, hcompact.of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans hu, curl_div hp, ?_, curl_mean hp hcompact hsub⟩
  intro x hx
  ext ⟨i,j⟩
  change entryFn (curl P) i j x = T.val (i,j)
  rw [curl_entry hp, show P = localize ζ (Constant.potential T) from rfl,
    localize_eq _ (he x hx)]
  exact Constant.curl_eval T hd i j x

/-- The specialization used for the two- and three-dimensional frame. -/
theorem constant_cutoff {K U : Set (X d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (T : V d) (hd : Milton.P8.dimOK d) :
    ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ U ∧
      (∀ x i, ∑ j, partialX j (entryFn τ i j) x = 0) ∧
      (∀ x ∈ K, τ x = T) ∧ (∫ x, τ x) = 0 := by
  exact constant_cutoff_all hK hU hKU T (by rcases hd with h|h <;> omega)

end Milton.Elastic.StressPotential
