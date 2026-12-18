import Milton.P14.Axes
import Milton.P14.Trace

/-!
For an arbitrary unit normal the rigid response projector has rank d.
Its hydrostatic coefficient is κ/(κ+c). The void projector is the
orthogonal complement. Both assertions persist as averaged diagonal
identities on every admissible moment.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8 Set
open scoped InnerProductSpace

variable {d : ℕ} {κ μ : ℝ} {n : X d}

def proj (R : Tensor d) (n : X d) : Tensor d :=
  ((strainJump n).map R.toLinearMap).starProjection

theorem direction_void (R : Tensor d) (n : X d) :
    direction .void R n = ContinuousLinearMap.id ℝ (V d) - proj R n := by
  unfold direction jump proj
  rw [Submodule.starProjection_orthogonal]

theorem phaseRoot_inverse (hd : 0 < d) (hk : 0 < κ) (hm : 0 < μ) :
    (phaseRoot d .void κ μ).inverse = phaseRoot d .rigid κ μ := by
  simp only [phaseRoot, responseEigen, Real.sqrt_inv]
  exact law_inverse hd (by positivity) (by positivity)

theorem direction_rigid (hd : 0 < d) (hk : 0 < κ) (hm : 0 < μ) (n : X d) :
    direction .rigid (phaseRoot d .rigid κ μ) n = proj (phaseRoot d .void κ μ) n := by
  have hr := (phaseRoot_root hd .void hk hm).1
  have hs := (phaseRoot_root hd .rigid hk hm).1
  have he : ((jump .rigid n).map (phaseRoot d .rigid κ μ).toLinearMap)ᗮ =
      (strainJump n).map (phaseRoot d .void κ μ).toLinearMap := by
    ext x
    rw [mem_map_orthogonal_iff hs, mem_map_iff_inverse hr,
      phaseRoot_inverse hd hk hm, jump, Submodule.orthogonal_orthogonal]
  exact congrArg (fun K : Submodule ℝ (V d) => K.starProjection) he

theorem proj_hydro (hd : 2 ≤ d) (hk : 0 < κ) (hm : 0 < μ) (hn : unitNormal n) :
    quad (proj (phaseRoot d .void κ μ) n) (hydro d) = hydroShare d κ μ := by
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  have h := add_pos hk (bulkShift_pos hd hm)
  let R := phaseRoot d .void κ μ
  let z := Real.sqrt (d*κ)
  let x := z / (κ + bulkShift d μ)
  have hx : x*(κ+bulkShift d μ) = z := div_mul_cancel₀ _ h.ne'
  have hr : root (iso d κ μ) R := by
    rw [← law_iso hd₀]
    exact phaseRoot_root hd₀ .void hk hm
  have he : R (eye d) = z • eye d := law_apply_eye hd₀ _ _
  have hp : proj R n (eye d) = R (x • normalDyad n) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact ⟨_, Submodule.smul_mem _ x (normalDyad_jump n), rfl⟩
    · rw [mem_map_orthogonal_iff hr.1, map_sub, he, hr.2, normal_balance hd₀ hn hx]
      exact Submodule.smul_mem _ _ (tangential_jump hn)
  change quad (proj R n) (hydro d) = _
  rw [quad, hydro_eq_eye, map_smul, hp, tensor_inner_smul_left, tensor_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hd'.le, hr.1.1, he, tensor_inner_smul_left,
    tensor_inner_smul_right, eye_inner, trace_normalDyad hn, mul_one, hydroShare]
  unfold x z
  rw [← mul_div_assoc, ← sq, Real.sq_sqrt (mul_pos hd' hk).le]
  field_simp

theorem proj_stats (hd : d = 2 ∨ d = 3) (hk : 0 < κ) (hm : 0 < μ)
    (B : Loads d) (hn : unitNormal n) :
    let M := proj (phaseRoot d .void κ μ) n
    quad M (hydro d) = hydroShare d κ μ ∧
    (∑ i, quad M (B.dev i)) = q d * devShare d κ μ := by
  have hr := (phaseRoot_root (show 0 < d by omega) .void hk hm).1
  have hn' : n ≠ 0 := by
    rintro rfl
    simp [unitNormal] at hn
  have h := loads_projection B ((strainJump n).map (phaseRoot d .void κ μ).toLinearMap)
  rw [finrank_map_jump hr hn'] at h
  have hq : (q d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos hd).ne'
  have hh := proj_hydro (show 2 ≤ d by omega) hk hm hn
  refine ⟨hh, ?_⟩
  rw [devShare, ← mul_div_assoc, mul_div_cancel_left₀ _ hq]
  change quad (proj (phaseRoot d .void κ μ) n) (hydro d) +
    (∑ i, quad (proj (phaseRoot d .void κ μ) n) (B.dev i)) = (d : ℝ) at h
  rw [hh] at h
  exact eq_sub_of_add_eq' h

theorem direction_stats (hd : d = 2 ∨ d = 3) (hk : 0 < κ) (hm : 0 < μ)
    (B : Loads d) (p : Phase) (hn : unitNormal n) :
    let M := direction p (phaseRoot d p κ μ) n
    quad M (hydro d) = momentEigen p (hydroShare d κ μ) ∧
    (∑ i, quad M (B.dev i)) = q d * momentEigen p (devShare d κ μ) := by
  have hd₀ : 0 < d := by omega
  have h := proj_stats hd hk hm B hn
  dsimp only
  cases p with
  | rigid =>
    rw [direction_rigid hd₀ hk hm]
    exact h
  | void =>
    rw [direction_void]
    have hu (F : V d) (hF : ⟪F,F⟫_ℝ = 1) :
        quad (ContinuousLinearMap.id ℝ (V d) - proj (phaseRoot d .void κ μ) n) F =
          1 - quad (proj (phaseRoot d .void κ μ) n) F := by
      rw [quad, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right, hF]
      rfl
    constructor
    · rw [hu _ (hydro_unit hd₀), h.1]
      rfl
    · simp only [fun i => hu (B.dev i) (B.dev_unit i), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.2, momentEigen]
      ring

theorem moment_stats (hd : d = 2 ∨ d = 3) (hk : 0 < κ) (hm : 0 < μ)
    (B : Loads d) (p : Phase) {M : Tensor d} (hM : M ∈ moments p (phaseRoot d p κ μ)) :
    quad M (hydro d) = momentEigen p (hydroShare d κ μ) ∧
    (∑ i, quad M (B.dev i)) = q d * momentEigen p (devShare d κ μ) := by
  let S : Set (Tensor d) := {T | quad T (hydro d) = momentEigen p (hydroShare d κ μ) ∧
    (∑ i, quad T (B.dev i)) = q d * momentEigen p (devShare d κ μ)}
  have hs : Convex ℝ S := by
    rintro X ⟨hx,hx'⟩ Y ⟨hy,hy'⟩ a b _ _ hab
    have hu (F : V d) : quad (a • X + b • Y) F = a * quad X F + b * quad Y F := by
      rw [quad, add_apply, inner_add_right,
        smul_apply, smul_apply,
        tensor_inner_smul_right, tensor_inner_smul_right]
      rfl
    constructor
    · rw [hu,hx,hy,← add_mul,hab,one_mul]
    · simp only [hu, Finset.sum_add_distrib, ← Finset.mul_sum, hx', hy', ← add_mul,
        hab, one_mul]
  change M ∈ S
  refine convexHull_min ?_ hs hM
  rintro _ ⟨n,hn,rfl⟩
  exact direction_stats hd hk hm B p hn

end Milton.P14
