import Milton.P8.PlanarCofactor
import Milton.P8.ModePairing
import Milton.P8.DualExists

/-! On the entire period, compatible strains have nonnegative
cofactor deficit. Its zero set consists exactly of cofactors of
equilibrated stresses. Polarization avoids any extra regularity of
the displacement or the material interface. -/

noncomputable section
namespace Milton.P8.Sheet
open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

variable {c : Cell 2} {F : V 2} {z y : Field 2} {p : Phase}

def whole (c : Cell 2) (z : Field 2) : ℝ := ∫ x, quad J (z x) ∂c.avg

theorem strain_deficit (h : strain c F z) : whole c z ≤ quad J F := by
  have hm {k : Fin 2 → ℤ} {u v : X 2 → ℝ} {a : ℝ}
      (hw : WavePair c.lattice k u v a) (hk : k ≠ 0) : quad J (modeVec c u z) ≤ 0 := by
    have ho := hw.orthogonal (p := .rigid) hk (F := F) (z := z) h
    change modeVec c u z ∈ (strainJump _)ᗮᗮ at ho
    rw [Submodule.orthogonal_orthogonal] at ho
    exact J_strain ho
  apply sub_nonpos.mp
  refine HasSum.nonpos (fun k => ?_) (quad_parseval_fluctuation J h.1)
  split
  · exact le_rfl
  · next hk => exact add_nonpos (hm (cw_pair _ k) hk) (hm (sw_pair _ k) hk)

theorem stress_balance (h : stress c F z) : whole c z = quad J F := by
  have hm {k : Fin 2 → ℤ} {u v : X 2 → ℝ} {a : ℝ}
      (hw : WavePair c.lattice k u v a) (hk : k ≠ 0) : quad J (modeVec c u z) = 0 :=
    J_stress (waveVector_ne _ hk) (hw.orthogonal (p := .void) hk (F := F) (z := z) h)
  apply sub_eq_zero.mp
  have hh : HasSum (fun _ : Fin 2 → ℤ => (0:ℝ)) (whole c z - quad J F) := by
    refine (quad_parseval_fluctuation J h.1).congr_fun fun k => ?_
    split
    · rfl
    · next hk => rw [hm (cw_pair _ k) hk,hm (sw_pair _ k) hk,zero_add]
  exact hh.unique hasSum_zero

theorem cofactor_upper (h : primal c p F z) : whole c z ≤ quad J F := by
  cases p with
  | void => exact strain_deficit h
  | rigid => exact (stress_balance h).le

theorem whole_line (hy : MemLp y 2 c.avg) (hz : MemLp z 2 c.avg) (t : ℝ) :
    whole c (y + t • z) = whole c y +
      2*t * (∫ x, ⟪y x,J (z x)⟫_ℝ ∂c.avg) + t^2 * whole c z := by
  have h1 := integrable_quad J hy
  have h2 := (integrable_inner hy (memLp_clm hz J)).const_mul (2*t)
  have h3 := (integrable_quad J hz).const_mul (t^2)
  unfold whole
  rw [← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  erw [← integral_add (h1.add h2) h3]
  apply integral_congr_ae
  filter_upwards with x
  exact quad_line J_self (y x) (z x) t

theorem cofactor_pair_zero (hz : primal c p F z) (he : whole c z = quad J F)
    (hy : primal c p 0 y) : (∫ x, ⟪y x,J (z x)⟫_ℝ ∂c.avg) = 0 := by
  by_contra hn
  let a := ∫ x, ⟪y x,J (z x)⟫_ℝ ∂c.avg
  let t := (1-whole c y) / (2*a)
  have ht : t * (2*a) = 1-whole c y := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have h := cofactor_upper (primal_add hy (primal_smul hz t))
  rw [whole_line (primal_atMean hy).2.1 (primal_atMean hz).2.1,zero_add,quad_smul_vec,he] at h
  change whole c y + 2*t*a + _ ≤ _ at h
  linarith

theorem cofactor_transfer (hz : primal c p F z) (he : whole c z = quad J F) :
    primal c p.other (J F) (fun x => J (z x)) := by
  have hm := primal_atMean hz
  refine dual_characterization c p ⟨fun n x => congrArg J (hm.1 n x),
    memLp_clm hm.2.1 J,?_⟩ (fun y hy => cofactor_pair_zero hz he hy)
  rw [J.integral_comp_comm (hm.2.1.integrable (by norm_num)),hm.2.2]

theorem quad_J_J (F : V 2) : quad J (J F) = quad J F := by
  rw [quad,J_twice,real_inner_comm]
  rfl

theorem to_rigid (h : dual c .void F z) :
    dual c .rigid (J F) (fun x => J (z x)) ∧
    whole c (fun x => J (z x)) = quad J (J F) := by
  have he := stress_balance h.1
  refine ⟨⟨cofactor_transfer (p := .rigid) h.1 he,?_⟩,?_⟩
  · filter_upwards [h.2] with x hx h
    rw [hx h,map_zero]
  · simp only [whole,quad_J_J] at he ⊢
    exact he

theorem to_void (h : dual c .rigid F z) (he : whole c z = quad J F) :
    dual c .void (J F) (fun x => J (z x)) := by
  refine ⟨cofactor_transfer (p := .void) h.1 he,?_⟩
  filter_upwards [h.2] with x hx h
  rw [hx h,map_zero]

end Milton.P8.Sheet
