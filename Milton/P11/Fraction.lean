import Milton.P11.PlanarLimit
import Milton.P8.PlanarStrict
import Milton.P14.Strict

/-!
# A prescribed positive shear at zero bulk

At a fixed material fraction choose the reference shear t=s/(2−s).
The entire open interval for s comes from strict reference data.
The resulting geometry works for every positive solid shear modulus.
-/

noncomputable section
namespace Milton.P11.Transfer
open Milton.Elastic Milton.Porous Milton.P8 Milton.Bounds Milton.Bounds.IsotropicPhase
open Milton.Companion.P14 Set
open scoped InnerProductSpace

variable {f t s : ℝ}

theorem range (ht : 0 < t) :
    LinearMap.range (iso 2 0 t).toLinearMap = (Submodule.span ℝ {eye 2})ᗮ := by
  ext H
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,eye_inner]
  constructor
  · rintro ⟨F,rfl⟩
    exact trace_image _ _
  · intro h
    obtain ⟨F,hF,_⟩ := preimage ht h
    exact ⟨F,hF⟩

theorem ref_cell (hf : 0 < f) (hf' : f < 1) (ht : 0 < t) (ht' : (4-3*f)*t < f) :
    ∃ c : Cell 2, c.frac = f ∧ response c .void reference (iso 2 0 t) ∧ finiteInterface c := by
  have hx : (0:ℝ) ∈ Ico 0 (maxHydro 2 1 1 f .void) := by
    refine ⟨le_rfl,?_⟩
    norm_num [maxHydro,bulkShift]
    have hp := sub_pos.mpr hf'
    positivity
  have hy : 2*t ∈ Ico 0 (maxShear 2 1 1 f .void) := by
    refine ⟨by positivity,?_⟩
    norm_num [maxShear,shearShift]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h := P14.strict_rectangle (Or.inl rfl) .void one_pos one_pos
    (iso_isotropic 2 1 1) hf hf' hx hy
  have he : law 2 0 (2*t) = iso 2 0 t := by simp [law]
  rw [he] at h
  exact planar_strict_normal pd_reference hf hf' h _ (eye_ne_zero (by decide)) (range ht)

theorem prescribe (hf : 0 < f) (hf' : f < 1) (hs : 0 < s) (hs' : s < f/(2-f)) :
    ∃ c : Cell 2, c.frac = f ∧ finiteInterface c ∧
      ∀ μ : ℝ, 0 < μ → incompressible c μ 0 (μ*s) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2-f)] at hs'
  have hs1 : s < 1 := by nlinarith
  let t := s/(2-s)
  have hp : 0 < 2-s := by linarith
  have ht : 0 < t := div_pos hs hp
  have ht' : (4-3*f)*t < f := by
    rw [show t = s/(2-s) from rfl,← mul_div_assoc,div_lt_iff₀ hp]
    linarith
  have he : s*(1+t) = 2*t := by
    unfold t
    field_simp
    ring
  obtain ⟨c,hc,hr,hi⟩ := ref_cell hf hf' ht ht'
  exact ⟨c,hc,hi,fun μ hμ => convert (hc.symm ▸ hf) (hc.symm ▸ hf') hr ht hs he hμ⟩

end Milton.P11.Transfer
