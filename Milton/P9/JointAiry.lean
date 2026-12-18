import Milton.P9.JointProfile
import Milton.P9.Normalized
import Milton.Common.CompactDerivative
import Milton.P8.Work

/-!
Elementary pressure transfers inside a straight bar. The two-coordinate
Airy formula turns a transverse second primitive into a compact symmetric
correction. The other transverse variables appear only in a common factor,
so no derivative of a narrow rod pressure enters the stress bound.
-/
noncomputable section
namespace Milton.P9.Joint
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i k : Fin d}
variable {f g : X d → ℝ} {σ τ : Field d}

def axis (i : Fin d) : X d := Pi.single i 1

def dyad (i k : Fin d) : V d := sym (fun j l => axis i j * axis k l)

def rankOne (i k : Fin d) (f : X d → ℝ) : Field d := fun x => f x • dyad i k

theorem coord (s : Fin d) : ContDiff ℝ ∞ (fun x : X d => x s) :=
  (ContinuousLinearMap.proj s : X d →L[ℝ] ℝ).contDiff

theorem coord_partial (s j : Fin d) (x : X d) :
    partialX j (fun y : X d => y s) x = axis j s := by
  let L : X d →L[ℝ] ℝ := ContinuousLinearMap.proj s
  change fderiv ℝ L x (Pi.single j 1) = _
  rw [L.hasFDerivAt.fderiv]
  rfl

theorem partial_comp {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (s j : Fin d) (x : X d) :
    partialX j (fun y => p (y s)) x = deriv p (x s) * axis j s := by
  have h := (hp.differentiable (by simp) (x s)).hasDerivAt.comp_hasFDerivAt x
    ((coord s).differentiable (by simp) x).hasFDerivAt
  rw [← coord_partial s j x]
  change partialX j (p ∘ fun y : X d => y s) x = _
  rw [partialX,h.fderiv]
  rfl

theorem in_cube {x : X d} (h : ∀ j, x j ∈ Ioo (-1:ℝ) 1) :
    x ∈ interior (barBox d) := by
  rw [mem_interior_iff_mem_nhds]
  have hv : ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ Ioo (-1:ℝ) 1 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (h j))
  filter_upwards [hv] with y hy
  exact ⟨fun j => (hy j).1.le,fun j => (hy j).2.le⟩

theorem compact_correction (ht : tsupport σ ⊆ interior (barBox d)) :
    HasCompactSupport σ :=
  (show IsCompact (barBox d) from isCompact_Icc).of_isClosed_subset
    (isClosed_tsupport _) (ht.trans interior_subset)

theorem div_add (hs : ContDiff ℝ ∞ σ) (ht : ContDiff ℝ ∞ τ)
    (x : X d) (j : Fin d) :
    divStress (fun y => σ y + τ y) x j = divStress σ x j + divStress τ x j := by
  unfold divStress
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => partialX_add (contDiff_coeff hs j l)
    (contDiff_coeff ht j l) l x

theorem div_sub (hs : ContDiff ℝ ∞ σ) (ht : ContDiff ℝ ∞ τ)
    (x : X d) (j : Fin d) :
    divStress (fun y => σ y - τ y) x j = divStress σ x j - divStress τ x j := by
  unfold divStress
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => partialX_sub (contDiff_coeff hs j l)
    (contDiff_coeff ht j l) l x

/-- Integrate the divergence of the stress row multiplied by a coordinate.
This avoids requiring separate mean identities for each derivative term. -/
theorem corrected (hs : ContDiff ℝ ∞ σ) (ht : tsupport σ ⊆ interior (barBox d))
    (hd : ∀ x j, divStress σ x j = 0) : LocalCorrection σ := by
  refine ⟨hs,ht,hd,?_⟩
  have hc := compact_correction ht
  have hi : Integrable σ := hs.continuous.integrable_of_hasCompactSupport hc
  ext ⟨i,j⟩
  change coeff i j (∫ x, σ x) = 0
  rw [← (coeff i j).integral_comp_comm hi]
  let m (k : Fin d) := fun x : X d => x j * (σ x).val (i,k)
  have hms (k : Fin d) : ContDiff ℝ ∞ (m k) := (coord j).mul (contDiff_coeff hs i k)
  have hmc (k : Fin d) : HasCompactSupport (m k) :=
    (hc.comp_left (g := coeff i k) (map_zero _)).mul_left
  have he : (fun x => coeff i j (σ x)) = fun x => ∑ k, partialX k (m k) x := by
    funext x
    have he' (k : Fin d) : partialX k (m k) x =
        x j * partialX k (fun y => (σ y).val (i,k)) x + (σ x).val (i,k) * axis k j := by
      unfold m
      rw [partialX_mul (coord j) (contDiff_coeff hs i k),coord_partial]
    simp_rw [he']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = x j * divStress σ x i + _
    rw [hd,mul_zero,zero_add]
    simp [axis,Pi.single_apply,coeff]
  have hi' (k : Fin d) : Integrable (partialX k (m k)) :=
    (partialX_contDiff (hms k) k).continuous.integrable_of_hasCompactSupport
      (compact_partialX (hmc k) k)
  rw [he,integral_finsetSum _ (fun k _ => hi' k)]
  exact Finset.sum_eq_zero fun k _ => integral_partialX_compact (hms k) (hmc k) k

theorem correction_add (hs : LocalCorrection σ) (ht : LocalCorrection τ) :
    LocalCorrection (fun x => σ x + τ x) :=
  corrected (hs.smooth.add ht.smooth)
    ((tsupport_add σ τ).trans (union_subset hs.inside ht.inside))
    (fun x j => by rw [div_add hs.smooth ht.smooth,hs.div,ht.div,add_zero])

theorem correction_zero (d : ℕ) : LocalCorrection (fun _ : X d => (0 : V d)) := by
  refine ⟨contDiff_const,?_,?_,by simp⟩
  · simp
  · intro x j
    exact Finset.sum_eq_zero fun k _ => partialX_const 0 k x

theorem rank_smooth (i k : Fin d) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rankOne i k f) := hf.smul contDiff_const

theorem rank_div (i k : Fin d) (hf : ContDiff ℝ ∞ f) (x : X d) (j : Fin d) :
    divStress (rankOne i k f) x j =
      (axis i j * partialX k f x + axis k j * partialX i f x)/2 := by
  have h (l : Fin d) : partialX l (fun y => (rankOne i k f y).val (j,l)) x =
      (axis i j * (axis k l * partialX l f x) + axis k j * (axis i l * partialX l f x))/2 := by
    change partialX l (fun y => f y * ((axis i j * axis k l + axis i l * axis k j)/2)) x = _
    rw [partialX_mul hf contDiff_const,partialX_const]
    ring
  have h₁ (r : Fin d) : ∑ l, axis r l * partialX l f x = partialX r f x := by
    simp [axis,Pi.single_apply]
  unfold divStress
  simp_rw [h]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₁,h₁]

/-- Dependence on all coordinates other than i and k is unrestricted
except for smoothness. -/
def separated (i k : Fin d) (β : X d → ℝ) (p q : ℝ → ℝ) (x : X d) : ℝ :=
  β x * (p (x i) * q (x k))

variable {β : X d → ℝ} {p q : ℝ → ℝ}

theorem sep_smooth (i k : Fin d) (hb : ContDiff ℝ ∞ β)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (separated i k β p q) :=
  hb.mul ((hp.comp (coord i)).mul (hq.comp (coord k)))

theorem sep_i (hne : k ≠ i) (hb : ContDiff ℝ ∞ β) (hi : ∀ x, partialX i β x = 0)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : X d) :
    partialX i (separated i k β p q) x = separated i k β (deriv p) q x := by
  have hs : ContDiff ℝ ∞ (fun y : X d => p (y i)) := hp.comp (coord i)
  have ht : ContDiff ℝ ∞ (fun y : X d => q (y k)) := hq.comp (coord k)
  unfold separated
  rw [partialX_mul hb (hs.mul ht),hi,partialX_mul hs ht,partial_comp hp,partial_comp hq]
  simp [axis,hne,mul_comm]

theorem sep_k (hne : k ≠ i) (hb : ContDiff ℝ ∞ β) (hk : ∀ x, partialX k β x = 0)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : X d) :
    partialX k (separated i k β p q) x = separated i k β p (deriv q) x := by
  have hs : ContDiff ℝ ∞ (fun y : X d => p (y i)) := hp.comp (coord i)
  have ht : ContDiff ℝ ∞ (fun y : X d => q (y k)) := hq.comp (coord k)
  unfold separated
  rw [partialX_mul hb (hs.mul ht),hk,partialX_mul hs ht,partial_comp hp,partial_comp hq]
  simp [axis,hne.symm]


/-- In the i,k plane use the cofactor of the Hessian of θ(t) H(s).
The mixed dyad contains a factor of 1/2 from symmetrization. -/
def airy (i k : Fin d) (β : X d → ℝ) (θ H : ℝ → ℝ) : Field d := fun x =>
  rankOne i i (separated i k β θ (deriv (deriv H))) x +
  rankOne k k (separated i k β (deriv (deriv θ)) H) x -
  (rankOne i k (separated i k β (deriv θ) (deriv H)) x +
   rankOne i k (separated i k β (deriv θ) (deriv H)) x)

variable {θ H : ℝ → ℝ}

theorem airy_smooth (i k : Fin d) (hb : ContDiff ℝ ∞ β)
    (ht : ContDiff ℝ ∞ θ) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (airy i k β θ H) := by
  have h₁ := rank_smooth i i (sep_smooth i k hb ht (smooth_deriv (smooth_deriv hh)))
  have h₂ := rank_smooth k k (sep_smooth i k hb (smooth_deriv (smooth_deriv ht)) hh)
  have h₃ := rank_smooth i k (sep_smooth i k hb (smooth_deriv ht) (smooth_deriv hh))
  exact (h₁.add h₂).sub (h₃.add h₃)

theorem airy_div (hne : k ≠ i) (hb : ContDiff ℝ ∞ β)
    (hi : ∀ x, partialX i β x = 0) (hk : ∀ x, partialX k β x = 0)
    (ht : ContDiff ℝ ∞ θ) (hh : ContDiff ℝ ∞ H) (x : X d) (j : Fin d) :
    divStress (airy i k β θ H) x j = 0 := by
  have h₁ := sep_smooth i k hb ht (smooth_deriv (smooth_deriv hh))
  have h₂ := sep_smooth i k hb (smooth_deriv (smooth_deriv ht)) hh
  have h₃ := sep_smooth i k hb (smooth_deriv ht) (smooth_deriv hh)
  have ha := rank_smooth i i h₁
  have hc := rank_smooth k k h₂
  have he := rank_smooth i k h₃
  unfold airy
  rw [div_sub (ha.add hc) (he.add he),div_add ha hc,div_add he he,
    rank_div _ _ h₁,rank_div _ _ h₂,rank_div _ _ h₃,
    sep_i hne hb hi ht (smooth_deriv (smooth_deriv hh)),
    sep_k hne hb hk (smooth_deriv (smooth_deriv ht)) hh,
    sep_k hne hb hk (smooth_deriv ht) (smooth_deriv hh),
    sep_i hne hb hi (smooth_deriv ht) (smooth_deriv hh)]
  ring

theorem jet_zero {φ : ℝ → ℝ} {t : ℝ} (h : t ∉ tsupport φ) :
    φ t = 0 ∧ deriv φ t = 0 ∧ deriv (deriv φ) t = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport h,
   image_eq_zero_of_notMem_tsupport (fun s => h (tsupport_deriv_subset s)),
   image_eq_zero_of_notMem_tsupport
    (fun s => h (tsupport_deriv_subset (tsupport_deriv_subset s)))⟩

theorem airy_support (i k : Fin d) (β : X d → ℝ) (θ H : ℝ → ℝ) :
    tsupport (airy i k β θ H) ⊆
      (fun x : X d => x i) ⁻¹' tsupport θ ∩
      ((fun x : X d => x k) ⁻¹' tsupport H ∩ tsupport β) := by
  refine closure_minimal ?_ (((isClosed_tsupport θ).preimage (continuous_apply i)).inter
    (((isClosed_tsupport H).preimage (continuous_apply k)).inter (isClosed_tsupport β)))
  intro x hx
  refine ⟨?_,?_,?_⟩
  · by_contra h
    obtain ⟨a,b,c⟩ := jet_zero h
    apply hx
    simp [airy,rankOne,separated,a,b,c]
  · by_contra h
    obtain ⟨a,b,c⟩ := jet_zero h
    apply hx
    simp [airy,rankOne,separated,a,b,c]
  · by_contra h
    apply hx
    simp [airy,rankOne,separated,image_eq_zero_of_notMem_tsupport h]

theorem airy_plateau (i k : Fin d) (β : X d → ℝ) (H : ℝ → ℝ) (x : X d)
    (ht : θ =ᶠ[𝓝 (x i)] fun _ => 1) :
    airy i k β θ H x = (β x * deriv (deriv H) (x k)) • dyad i i := by
  have h₁ : deriv θ (x i) = 0 := by simpa using ht.deriv_eq
  have h₂ : deriv (deriv θ) (x i) = 0 := by simpa using ht.deriv.deriv_eq
  simp [airy,rankOne,separated,h₁,h₂,ht.self_of_nhds]

def airyBound (i k : Fin d) (B A C : ℝ) :=
  B * (A*C) * (‖dyad i i‖ + ‖dyad k k‖ + 2*‖dyad i k‖)

theorem airy_bound {B A C : ℝ} (i k : Fin d)
    (hb : ∀ x, |β x| ≤ B) (ht : Jet A θ) (hh : Jet C H) (x : X d) :
    ‖airy i k β θ H x‖ ≤ airyBound i k B A C := by
  have h₀ (u v : Fin d) {p q : ℝ → ℝ} (hp : ∀ t, |p t| ≤ A) (hq : ∀ t, |q t| ≤ C) :
      ‖rankOne u v (separated i k β p q) x‖ ≤ B * (A*C) * ‖dyad u v‖ := by
    rw [rankOne,norm_smul,Real.norm_eq_abs,separated,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb x)
      (mul_le_mul (hp _) (hq _) (abs_nonneg _) ((abs_nonneg _).trans (hp (x i))))
      (by positivity) ((abs_nonneg _).trans (hb x))) (norm_nonneg _)
  have h₁ := h₀ i i ht.value hh.curvature
  have h₂ := h₀ k k ht.curvature hh.value
  have h₃ := h₀ i k ht.slope hh.slope
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    ((norm_add_le _ _).trans (add_le_add h₃ h₃))).trans ?_)
  unfold airyBound
  exact le_of_eq (by ring)

end Milton.P9.Joint
